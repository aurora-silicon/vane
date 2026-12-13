module

import Vane.Cli.Common
import Vane.Cli.Inspect
import Vane.Cli.Conv
import Vane.Cli.Ops
import Vane.Cli.Graph

open Vane.Cli

public def main (args : List String) : IO UInt32 := do
  match args with
  | "validate" :: rest => cmdValidate rest
  | "compile-conv1x1" :: rest => cmdCompileConv1x1 rest
  | "compile-linear" :: rest => cmdCompileLinear rest
  | "compile-conv3x3" :: rest => cmdCompileConv3x3 rest
  | "compile-pe" :: rest => cmdCompilePe rest
  | "compile-lut" :: rest => cmdCompileLut rest
  | "compile-pool" :: rest => cmdCompilePool rest
  | "compile-reduce" :: rest => cmdCompileReduce rest
  | "compile-view" :: rest => cmdCompileView rest
  | "compile-matmul" :: rest => cmdCompileMatmul rest
  | "compile-graph" :: rest => cmdCompileGraph rest
  | "compile-onnx" :: rest => cmdCompileOnnx rest
  | "inspect-safetensors" :: rest => cmdInspectSafeTensors rest
  | "sim-hwx" :: rest => cmdSimHwx rest
  | "--help" :: _ | "-h" :: _ | [] =>
    IO.println usage
    return 0
  | cmd :: _ =>
    IO.eprintln s!"error: unknown subcommand '{cmd}'"
    IO.eprintln usage
    return 1
