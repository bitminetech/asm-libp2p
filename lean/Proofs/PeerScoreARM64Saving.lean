import Proofs.PeerScoreARM64Facts
import Proofs.PeerScoreARM64Held
import Proofs.BehaviourPenaltyARM64Conversion
import Proofs.ScoreDeliveryARM64Min
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


structure Saving (c : Call) (s t : State) (i k : Nat) : Prop where
  pc : t.pc = c.base+word (4*i)
  sp : t.sp = c.frame
  live : t.status = .Running
  frame : Same c s t.mem
  saved : Saved c s t.mem k
  keep : kept s t
  old : ∀ j : BitVec 5, j ≠ 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

theorem savePair (e : Boundary c s) {k : Nat} (h : Saved c s m k) (fr : Same c s m)
    (hi : k+1 < 12) :
    let n := (m.write64 (c.frame+word (8*k)) (savedValue c s k)).write64
      (c.frame+word (8*(k+1))) (savedValue c s (k+1))
    Saved c s n (k+2) ∧ Same c s n := by
  have ha := h.next e (by omega)
  have fa := Same.writeAt e fr (.inl (c.localAt (8*k) (by omega) (by omega))) (savedValue c s k)
  exact ⟨ha.next e hi,Same.writeAt e fa (.inl (c.localAt (8*(k+1)) (by omega) (by omega))) _⟩

end Libp2p.PeerScore.ARM64
