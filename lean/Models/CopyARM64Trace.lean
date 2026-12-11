import Models.CopyARM64

namespace Libp2p.Copy.ARM64

open Arm64

structure DataAccess where
  address : Word
  count : Nat
  write : Bool
  deriving DecidableEq

abbrev Site := Fin 46
abbrev Event := Word × List DataAccess

def accessAt (s : State) (site : Site) : List DataAccess :=
  match instructions[site.val] with
  | .ldr _ size _ _ (.Offset reg offset) =>
      [⟨s.readReg64 reg + offset, size.bytes, false⟩]
  | .ldr _ size _ _ (.PostIndex reg _) =>
      [⟨s.readReg64 reg, size.bytes, false⟩]
  | .str size _ (.PostIndex reg _) =>
      [⟨s.readReg64 reg, size.bytes, true⟩]
  | _ => []

def sitePC (base : Word) (site : Site) : Word := base + BitVec.ofNat 64 (4 * site.val)

inductive Observed (base : Word) : List Event → State → State → Prop where
  | done (s : State) : Observed base [] s s
  | step {s t final site trail} :
    StepAt (program base) base site s t → Observed base trail t final →
    Observed base ((s.pc, accessAt s site) :: trail) s final

def disjoint (a : Word) (access : DataAccess) : Prop :=
  ∀ i < access.count, a ≠ access.address + BitVec.ofNat 64 i

end Libp2p.Copy.ARM64
