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
"$vane" compile-matmul --target h17 --b 1 --m 12 --k 96 --n 4096 --scale .03125 --out-dir "$out/k96/program"
"$vane" validate --hwx "$out/k96/program/program.hwx" --sections "$out/k96/program" --check-tasks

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
