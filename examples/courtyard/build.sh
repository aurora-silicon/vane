#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 3 ]]; then
    printf 'Usage: %s NEW_FIXTURE_DIR VANE DRM_UAPI_DIR\n' "$0" >&2
    exit 2
fi
out=$(realpath -m -- "$1")
vane=$(command -v -- "$2")
vane=$(realpath -- "$vane")
uapi=$(realpath -- "$3")
here=$(cd -- "$(dirname -- "$0")" && pwd)
cxx=${CXX:-c++}
fixture_cxx=${HOST_CXX:-c++}
python=${PYTHON:-python3}
mkdir -- "$out"
mkdir -- "$out/k512"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

"$fixture_cxx" -std=c++20 -O2 -Wall -Wextra -Werror "$here/fixture.cpp" -o "$scratch/fixture"
"$scratch/fixture" "$out/k512"
"$python" "$here/prepare.py" "$out"
mv -- "$out/k512/"emitters-*.bin "$out/k96/"
"$python" - "$scratch/matmul.onnx" <<'PY'
import struct, sys

def varint(v: int) -> bytes:
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)

def field_varint(num: int, v: int) -> bytes:
    return varint((num << 3) | 0) + varint(v)

def field_bytes(num: int, data: bytes) -> bytes:
    return varint((num << 3) | 2) + varint(len(data)) + data

def field_str(num: int, s: str) -> bytes:
    return field_bytes(num, s.encode("utf-8"))

def field_f32(num: int, v: float) -> bytes:
    return varint((num << 3) | 5) + struct.pack("<f", v)

def value_info(name: str, dims: list[int]) -> bytes:
    shape = b"".join(field_bytes(1, field_varint(1, d)) for d in dims)
    tensor_type = field_varint(1, 10) + field_bytes(2, shape)  # FLOAT16 = 10
    type_proto = field_bytes(1, tensor_type)
    return field_str(1, name) + field_bytes(2, type_proto)

def attr_float(name: str, v: float) -> bytes:
    return field_str(1, name) + field_f32(2, v) + field_varint(20, 1)

def attr_int(name: str, v: int) -> bytes:
    return field_str(1, name) + field_varint(3, v) + field_varint(20, 2)

node = (
    field_str(1, "a")
    + field_str(1, "b")
    + field_str(2, "matmul")
    + field_str(3, "gemm0")
    + field_str(4, "Gemm")
    + field_bytes(5, attr_float("alpha", 0.03125))
    + field_bytes(5, attr_int("transA", 0))
    + field_bytes(5, attr_int("transB", 0))
)
graph = (
    field_bytes(1, node)
    + field_str(2, "courtyard_matmul")
    + field_bytes(11, value_info("a", [12, 96]))
    + field_bytes(11, value_info("b", [96, 4096]))
    + field_bytes(12, value_info("matmul", [12, 4096]))
)
opset = field_str(1, "") + field_varint(2, 13)
model = field_varint(1, 7) + field_bytes(7, graph) + field_bytes(8, opset)
with open(sys.argv[1], "wb") as f:
    f.write(model)
PY
"$vane" compile-onnx --target h17 --model "$scratch/matmul.onnx" --out-dir "$out/k96/program"
"$vane" validate --hwx "$out/k96/program/program.hwx" --check-tasks

for shader in courtyard solve solve-paired; do
    glslangValidator --target-env vulkan1.2 -o "$out/$shader.spv" "$here/$shader.comp"
    spirv-val --target-env vulkan1.2 "$out/$shader.spv"
done
flags=(-std=c++20 -O2 -Wall -Wextra -Werror -Wno-missing-field-initializers -D__user= -I "$uapi")
if [[ -n ${VULKAN_HEADERS:-} ]]; then
    flags+=(-I "$VULKAN_HEADERS")
fi
"$cxx" "${flags[@]}" "$here/courtyard.cpp" "${VULKAN_LOADER:--lvulkan}" -pthread -o "$out/courtyard"
cp -- "$here/"{measure,smoke,summarize}.py "$out/"
(
    cd "$out"
    find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS
    sha256sum --strict -c SHA256SUMS
)
