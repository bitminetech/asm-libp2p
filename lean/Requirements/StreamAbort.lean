import Reference.StreamAbort
import Requirements.StreamReset

namespace Libp2p.StreamAbort

structure Valid (q : Request) : Prop where
  reset : StreamReset.Valid q.reset
  actions : ShellEvent.Valid ⟨q.failure.extent,q.failure.offset,q.failure.count,2,12⟩

def Inputs (load : Word → Word) (state request actions : Word) (q : Request) :=
  load request = slot q ∧ load (request+8) = q.handle ∧ load (request+16) = q.failure.reason ∧
  load (state+slot q+24) = flags q ∧ load (state+slot q+32) = q.kind ∧
  load (state+slot q+352) = q.target ∧ load (state+slot q+48) = q.failure.tag ∧
  load actions = extent q ∧ load (actions+8) = offset q ∧ load (actions+16) = count q ∧
  StreamReset.Inputs load state request q.reset

def Outcome (q : Request) :=
  StreamReset.Outcome q.reset ∧
  (delivery q = .reset ↔ q.kind = 3 ∧ flags q &&& 128 ≠ 0 ∧
    24 ≤ q.failure.extent - (q.failure.offset + q.failure.count)) ∧
  (delivery q = .failed ↔ q.kind = 0 ∧ flags q &&& 1 ≠ 0 ∧ q.target = 3 ∧
    32 ≤ q.failure.extent - (q.failure.offset + q.failure.count))

end Libp2p.StreamAbort
