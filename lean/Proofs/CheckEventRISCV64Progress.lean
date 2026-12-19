import Models.CheckEventRISCV64Blocks
import Proofs.CheckEventDispatch
import Proofs.CheckEventRISCV64Flow
import Proofs.IdLessRISCV64Support

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine}

def Progress (c : Call) (p : Mapping) (s : Machine) (a b : Gate) :=
  ∀ {x t}, Seen c.a.q a → enabled c.a.q a → AtGate c p s x t a →
    ∃ u, Segment c.base c.caller t (events c a) u ∧ AtGate c p s x u b

def Advances (c : Call) (p : Mapping) (s : Machine) (a : Gate) :=
  Progress c p s a (following c.a.q a)

theorem blockBound (c : Call) (g : Gate) : (events c g).length ≤ 8 := by
  cases g <;> exact Nat.le_of_ble_eq_true rfl


theorem Fixed.update (h : Fixed c p s x t) (live : Stable p s u) (stack : u.regs.get? .x2 = some c.frame)
    (loaded : ImageMapped (p.view u) c.base) (mem : u.mem = t.mem) : Fixed c p s x u := by
  have viewEq : p.view u = p.view t := by unfold Placement.view; rw [mem]
  refine ⟨live,stack,mem.trans h.memory,loaded,?_,?_⟩
  · unfold loadWord
    rw [viewEq]
    exact h.inputs
  · unfold Same; rw [mem]; exact h.same

theorem word_pred (n : Nat) (h : 0 < n) : word (n-1) = word n - 1 := by
  have pos : n = n-1+1 := by omega
  conv => rhs; lhs; rw [pos]
  unfold word
  rw [BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm


end Libp2p.CheckEvent.RISCV64
