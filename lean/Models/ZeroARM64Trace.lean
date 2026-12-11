import Models.ZeroARM64
import Models.CopyARM64Trace

namespace Libp2p.Zero.ARM64

open Arm64

abbrev DataAccess := Libp2p.Copy.ARM64.DataAccess
abbrev Event := Address × List DataAccess

def accessAt (s : State) (site : Site) : List DataAccess :=
  match instructions[site.val] with
  | .ldr _ size _ _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, false⟩]
  | .str size _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, true⟩]
  | _ => []

inductive Observed (base : Address) : List Site → List Event → State → State → Prop where
  | done (s : State) : Observed base [] [] s s
  | step {i siteTrail accesses s t final} :
      StepAt base i s t → Observed base siteTrail accesses t final →
      Observed base (i :: siteTrail) ((s.pc, accessAt s i) :: accesses) s final

/-- Deterministic data and fetch events along the specified instruction sequence. -/
def events (base : Address) : List Site → State → List Event
  | [], _ => []
  | site :: tail, s =>
    (s.pc, accessAt s site) :: events base tail
      ((program base).evalInst instructions[site.val]! s)

end Libp2p.Zero.ARM64
