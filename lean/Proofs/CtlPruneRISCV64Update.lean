import Proofs.CtlPruneRISCV64Test
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos : Nat} {f : Fields}


theorem Slots.moveWords (e : Boundary c p s) (h : Slots c s m pos f)
    (ok : pos+(answer c pos).next.toNat ≤ c.a.q.input.length) :
    Slots c s (((m).write64 (c.frame+40) (c.a.cursor pos + (answer c pos).next)).write64 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)) (pos+(answer c pos).next.toNat) f := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+32) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+32) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [RandomBlock.store_load]; exact cursorAdvance _ _ _
  · rw [RandomBlock.store_load]; exact remaining _ _ _ ok
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Slots.topicWords (e : Boundary c p s) (h : Slots c s m pos f)
    (pos0 : Nat) :
    Slots c s (((m).write64 (c.frame+56) (c.a.cursor pos0 + (answer c pos0).value)).write64 (c.frame+64) ((answer c pos0).length)) pos ⟨pos0+(answer c pos0).value.toNat,(answer c pos0).length,f.delay⟩ := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+32) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+32) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [RandomBlock.store_load]; dsimp only; rw [← cursorMove]; simp [word]
  · exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Slots.delayWords (e : Boundary c p s) (h : Slots c s m pos f)
    (pos0 : Nat) :
    Slots c s ((m).write64 (c.frame+72) (duration (answer c pos0).value)) pos {f with delay := duration (answer c pos0).value} := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+32) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · exact RandomBlock.store_load _ _ _

theorem Slots.selectWords (e : Boundary c p s) (h : Slots c s m pos f)
    (idx : Nat) :
    Slots c s ((m).write64 (c.frame+32) (c.a.cell idx)) pos f (c.a.cell idx) := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+8) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+16) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+24) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Reply.temp (e : Boundary c p s) (h : Reply c pos m) (w : c.localWord x)
    (off : ∀ j : Nat, 80 ≤ j → j < 128 → x ≠ c.frame+word j) (v : Word) :
    Reply c pos (m.write64 x v) := by
  constructor
  · exact (keepStore _ _ (e.isolated _ w (c.frame+80) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (off 80 (by decide) (by decide))).flip).whole.trans h.found
  · exact (keepStore _ _ (e.isolated _ w (c.frame+88) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (off 88 (by decide) (by decide))).flip).whole.trans h.field
  · exact (keepStore _ _ (e.isolated _ w (c.frame+96) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (off 96 (by decide) (by decide))).flip).whole.trans h.wire
  · exact (keepStore _ _ (e.isolated _ w (c.frame+104) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (off 104 (by decide) (by decide))).flip).whole.trans h.value
  · exact (keepStore _ _ (e.isolated _ w (c.frame+112) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (off 112 (by decide) (by decide))).flip).whole.trans h.size
  · exact (keepStore _ _ (e.isolated _ w (c.frame+120) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (off 120 (by decide) (by decide))).flip).whole.trans h.step

theorem low40 (c : Call) : ∀ j : Nat, 80 ≤ j → j < 128 → c.frame+40 ≠ c.frame+word j := by
  intro j lo hi eq
  have bad := congrArg BitVec.toNat ((BitVec.add_right_inj c.frame).mp eq)
  simp [word,Nat.mod_eq_of_lt (show j < 2^64 by omega)] at bad
  omega

theorem low48 (c : Call) : ∀ j : Nat, 80 ≤ j → j < 128 → c.frame+48 ≠ c.frame+word j := by
  intro j lo hi eq
  have bad := congrArg BitVec.toNat ((BitVec.add_right_inj c.frame).mp eq)
  simp [word,Nat.mod_eq_of_lt (show j < 2^64 by omega)] at bad
  omega

theorem low56 (c : Call) : ∀ j : Nat, 80 ≤ j → j < 128 → c.frame+56 ≠ c.frame+word j := by
  intro j lo hi eq
  have bad := congrArg BitVec.toNat ((BitVec.add_right_inj c.frame).mp eq)
  simp [word,Nat.mod_eq_of_lt (show j < 2^64 by omega)] at bad
  omega

end Libp2p.CtlPrune.RISCV64
