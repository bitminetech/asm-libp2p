import Models.CheckEventARM64Blocks
import Proofs.CheckEventDispatch
import Proofs.CheckEventARM64Segments
import Proofs.OnStreamCloseARM64Ready
import Proofs.VarintLengthARM64

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State}

def Progress (c : Call) (s : State) (a b : Gate) :=
  ∀ {x t}, Seen c.a.q a → enabled c.a.q a → AtGate c s x t a →
    ∃ u, Segment c.base t (events c a) u ∧ AtGate c s x u b

def Advances (c : Call) (s : State) (a : Gate) :=
  Progress c s a (following c.a.q a)

theorem blockBound (c : Call) (g : Gate) : (events c g).length ≤ 8 := by
  cases g <;> exact Nat.le_of_ble_eq_true rfl


theorem Fixed.update (h : Fixed c s x t) (live : u.status = .Running) (stack : u.sp = c.frame)
    (keep : kept t u) (mem : u.mem = t.mem) : Fixed c s x u :=
  ⟨live,stack,⟨keep.1.trans h.keep.1, fun j hj => (keep.2 j hj).trans (h.keep.2 j hj)⟩,
   mem.trans h.memory, by rw [mem]; exact h.loaded, by rw [mem]; exact h.inputs,
   by rw [mem]; exact h.reads, by rw [mem]; exact h.bytes, by rw [mem]; exact h.same⟩

theorem word_pred (n : Nat) (h : 0 < n) : word (n-1) = word n - 1 := by
  have pos : n = n-1+1 := by omega
  conv => rhs; lhs; rw [pos]
  unfold word
  rw [BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm


end Libp2p.CheckEvent.ARM64
