import Proofs.CtlPruneARM64Test

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem Slots.moveWords (e : Boundary c s) (h : Slots c s m pos f)
    (ok : pos+(answer c pos).next.toNat ≤ c.a.q.input.length) :
    Slots c s (((m).write64 (c.frame+40) (c.a.cursor pos + (answer c pos).next)).write64 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)) (pos+(answer c pos).next.toNat) f := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.fp
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [RandomBlock.store_load]; exact cursorAdvance _ _ _
  · rw [RandomBlock.store_load]; exact remaining _ _ _ ok
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Slots.topicWords (e : Boundary c s) (h : Slots c s m pos f)
    (pos0 : Nat) :
    Slots c s (((m).write64 (c.frame+56) (c.a.cursor pos0 + (answer c pos0).value)).write64 (c.frame+64) ((answer c pos0).length)) pos ⟨pos0+(answer c pos0).value.toNat,(answer c pos0).length,f.delay⟩ := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.fp
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [RandomBlock.store_load]; dsimp only; rw [← cursorMove]; simp [word]
  · exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Slots.delayWords (e : Boundary c s) (h : Slots c s m pos f)
    (pos0 : Nat) :
    Slots c s ((m).write64 (c.frame+72) (duration (answer c pos0).value)) pos {f with delay := duration (answer c pos0).value} := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.fp
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cells
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · exact RandomBlock.store_load _ _ _

theorem Slots.selectWords (e : Boundary c s) (h : Slots c s m pos f)
    (idx : Nat) :
    Slots c s ((m).write64 (c.frame+32) (c.a.cell idx)) pos f (c.a.cell idx) := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.fp
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.link
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.request
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.topics
  · exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.cursor
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.left
  · intro small
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.start small
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.size
  · rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact h.delay

theorem Reply.temp (e : Boundary c s) (h : Reply c pos m) (w : c.localWord x)
    (off : ∀ j : Nat, 80 ≤ j → j < 128 → x ≠ c.frame+word j) (v : Word) :
    Reply c pos (m.write64 x v) := by
  constructor
  · exact (keepStore _ _ (e.isolated _ w (c.frame+80) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (off 80 (by decide) (by decide))).flip).whole.trans h.found
  · exact (keepStore _ _ (e.isolated _ w (c.frame+88) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (off 88 (by decide) (by decide))).flip).whole.trans h.field
  · exact (keepStore _ _ (e.isolated _ w (c.frame+96) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (off 96 (by decide) (by decide))).flip).whole.trans h.wire
  · exact (keepStore _ _ (e.isolated _ w (c.frame+104) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (off 104 (by decide) (by decide))).flip).whole.trans h.value
  · exact (keepStore _ _ (e.isolated _ w (c.frame+112) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (off 112 (by decide) (by decide))).flip).whole.trans h.size
  · exact (keepStore _ _ (e.isolated _ w (c.frame+120) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))) (off 120 (by decide) (by decide))).flip).whole.trans h.step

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

end Libp2p.CtlPrune.ARM64
