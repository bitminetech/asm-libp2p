import Models.CheckEventX86_64Blocks
import Proofs.CheckEventDispatch
import Proofs.CheckEventX86_64Segments
import Proofs.PbNextX86_64Invariant

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu}

def Progress (c : Call) (r : Rights) (s : Cpu) (a b : Gate) :=
  ∀ {x t}, Seen c.a.q a → enabled c.a.q a → AtGate c s x t a →
    ∃ u, Segment r c.base t (events c a) u ∧ AtGate c s x u b

def Advances (c : Call) (r : Rights) (s : Cpu) (a : Gate) :=
  Progress c r s a (following c.a.q a)

theorem blockBound (c : Call) (g : Gate) : (events c g).length ≤ 8 := by
  cases g <;> exact Nat.le_of_ble_eq_true rfl


theorem Fixed.update (h : Fixed c s x t) (live : u.ms = none) (stack : u.regs.rsp = c.frame)
    (keep : saved u = saved t) (mem : u.mem = t.mem) : Fixed c s x u :=
  ⟨live,stack,keep.trans h.keep,mem.trans h.memory,by rw [mem]; exact h.loaded,
    by rw [mem]; exact h.inputs,mem.trans h.same⟩

theorem word_pred (n : Nat) (h : 0 < n) : word (n-1) = word n - 1 := by
  have pos : n = n-1+1 := by omega
  conv => rhs; lhs; rw [pos]
  unfold word
  rw [BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm


end Libp2p.CheckEvent.X86_64
