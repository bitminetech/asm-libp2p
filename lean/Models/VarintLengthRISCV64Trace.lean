import Models.VarintLengthRISCV64
import Proofs.VarintLength

namespace Libp2p.VarintLength.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def event (base : Address) (site : Fin 10) (data : Option Address) : Observation :=
  let location := sitePC base site
  ⟨location, granulesAt location (siteAt site).encoding, data⟩

def entryTrace (base input : Address) : List Observation :=
  [event base 0 (some input), event base 1 none, event base 2 none]

def iterationTrace (base : Address) : List Observation :=
  [event base 3 none, event base 4 none, event base 5 none, event base 6 none]

def finishTrace (base output : Address) : List Observation :=
  [event base 3 none, event base 7 (some output), event base 8 none, event base 9 none]

def callTrace (base input output : Address) (value : BitVec 64) : List Observation :=
  entryTrace base input ++
  (List.replicate (reference (UInt64.ofBitVec value) - 1) (iterationTrace base)).flatten ++
  finishTrace base output

end Libp2p.VarintLength.RISCV64
