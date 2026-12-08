module

public import Vane.VerifiedHwx

public section

namespace Vane.Cli

open Vane.Sections
open Vane.VerifiedHwx

private def writeBundleFiles
    (dir : System.FilePath) (hwx : ByteArray) (secs : LoadSections)
    (manifest : String) (lutBytes? : Option ByteArray := none) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "program.hwx") hwx
  IO.FS.writeBinFile (dir / "generic.bin") secs.generic
  IO.FS.writeBinFile (dir / "operation.bin") secs.operation
  IO.FS.writeBinFile (dir / "procedure.bin") secs.procedure
  IO.FS.writeBinFile (dir / "text-properties.bin") secs.textProperties
  if let some lutBs := lutBytes? then
    IO.FS.writeBinFile (dir / "lut.bin") lutBs
  IO.FS.writeFile (dir / "manifest.json") manifest

/-- Sanctioned disk writer for compiled HWX bundles. Accepts only a sealed `VerifiedHwx` token
    and writes `program.hwx`, the four LOAD section binaries, optional `lut.bin`, and
    `manifest.json` strictly from `vh.hwx` and `vh.sections`. -/
def writeVerifiedHwxBundle
    (dir : System.FilePath) (vh : VerifiedHwx) (manifest : String)
    (lutBytes? : Option ByteArray := none) : IO Unit :=
  writeBundleFiles dir vh.hwx vh.sections manifest lutBytes?

/-- Sanctioned disk writer for synthetic demo HWX bundles (`emit-demo`). Accepts only a
    sealed `VerifiedDemoHwx` token, statically separated from compiled `VerifiedHwx` bundles. -/
def writeVerifiedDemoBundle
    (dir : System.FilePath) (vd : VerifiedDemoHwx) (manifest : String) : IO Unit :=
  writeBundleFiles dir vd.hwx vd.sections manifest none

end Vane.Cli
