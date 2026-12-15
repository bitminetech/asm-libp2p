import Proofs.Baseline

namespace Libp2p.DerContract

open Discv5.Baseline

inductive Profile where
  | linuxX86 | windowsX86 | macosX86 | linuxArm | windowsArm | macosArm | linuxRV
  deriving DecidableEq

/-- Static linker coordinates, plus the slide supplied by the target loader.
The image coordinates are virtual addresses (PE preferred image base + RVA). -/
structure Load (profile : Profile) where
  linkedEntry : Address
  linkedCall : Address
  slide : Address
  actualEntry : Address
  actualCall : Address
  entryIdentity : actualEntry = linkedEntry + slide
  callIdentity : actualCall = linkedCall + slide
  pageSlide : slide.toNat % (if profile = .macosArm then 16384 else 4096) = 0
  elfFixed : (profile = .linuxArm ∨ profile = .linuxX86 ∨ profile = .linuxRV) → slide = 0
  entryNoWrap : actualEntry.toNat = ((linkedEntry.toNat : Int) + slide.toInt)
  callNoWrap : actualCall.toNat = ((linkedCall.toNat : Int) + slide.toInt)
  displacement : Address
  linkedTarget : linkedCall + displacement = linkedEntry

def LoadPreserved (p : Profile) : Prop :=
  ∀ load : Load p, load.actualCall + load.displacement = load.actualEntry

def Profile.callLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | _ => 4

def Profile.stack : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 0

inductive ExternalAction where
  | allocate | release | transfer | suspend | callback | os | publish | acknowledge
  deriving DecidableEq

end Libp2p.DerContract
