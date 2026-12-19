import Proofs.CtlPruneARM64View
import Proofs.CtlPruneInput

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Slots (c : Call) (s : State) (m : Arm64.Memory)
    (pos : Nat) (f : Fields) (dest : Word := c.a.cells) : Prop where
  fp : m.read64 (c.frame) = s.readReg64 .x29
  link : m.read64 (c.frame+8) = c.caller
  request : m.read64 (c.frame+16) = c.a.request
  topics : m.read64 (c.frame+24) = c.a.topics
  cells : m.read64 (c.frame+32) = dest
  cursor : m.read64 (c.frame+40) = c.a.cursor pos
  left : m.read64 (c.frame+48) = word (c.a.q.input.length-pos)
  start : f.size.toNat ≤ 256 → m.read64 (c.frame+56) = c.a.cursor f.start
  size : m.read64 (c.frame+64) = f.size
  delay : m.read64 (c.frame+72) = f.delay

variable {pos : Nat} {f : Fields} {dest : Word}

def savedSlot (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72

theorem savedLocal (h : savedSlot c x) : c.localWord x := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (.inl rfl)
  · exact (.inr (.inl rfl))
  · exact (.inr (.inr (.inl rfl)))
  · exact (.inr (.inr (.inr (.inl rfl))))
  · exact (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))

theorem savedFrame (h : savedSlot c x) (hx : covers x 8 y) :
    covers c.frame 128 y := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx.within (by decide)
  · exact covers.slice (i := 8) hx (by decide)
  · exact covers.slice (i := 16) hx (by decide)
  · exact covers.slice (i := 24) hx (by decide)
  · exact covers.slice (i := 32) hx (by decide)
  · exact covers.slice (i := 40) hx (by decide)
  · exact covers.slice (i := 48) hx (by decide)
  · exact covers.slice (i := 56) hx (by decide)
  · exact covers.slice (i := 64) hx (by decide)
  · exact covers.slice (i := 72) hx (by decide)

theorem Slots.keep (h : Slots c s m pos f dest)
    (eq : ∀ a, savedSlot c a → Unchanged m n a 8) : Slots c s n pos f dest :=
  ⟨(eq _ (.inl rfl)).whole.trans h.fp,
   (eq _ (.inr (.inl rfl))).whole.trans h.link,
   (eq _ (.inr (.inr (.inl rfl)))).whole.trans h.request,
   (eq _ (.inr (.inr (.inr (.inl rfl))))).whole.trans h.topics,
   (eq _ (.inr (.inr (.inr (.inr (.inl rfl)))))).whole.trans h.cells,
   (eq _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).whole.trans h.cursor,
   (eq _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).whole.trans h.left,
   fun hsz => (eq _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).whole.trans (h.start hsz),
   (eq _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).whole.trans h.size,
   (eq _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))).whole.trans h.delay⟩

theorem Slots.temp (e : Boundary c s) (h : Slots c s m pos f dest) (w : c.localWord x)
    (off : ¬savedSlot c x) (v : Word) : Slots c s (m.write64 x v) pos f dest :=
  h.keep fun y k => keepStore m v (e.isolated x w y (savedLocal k) (by rintro rfl; exact off k)).flip

theorem temp80 (c : Call) : ¬savedSlot c (c.frame+80) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp88 (c : Call) : ¬savedSlot c (c.frame+88) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp96 (c : Call) : ¬savedSlot c (c.frame+96) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp104 (c : Call) : ¬savedSlot c (c.frame+104) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp112 (c : Call) : ¬savedSlot c (c.frame+112) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp120 (c : Call) : ¬savedSlot c (c.frame+120) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem savedWords (e : Boundary c s) (m : Arm64.Memory) :
    Slots c s (((((((((((m).write64 (c.frame) (s.readReg64 .x29)).write64 (c.frame+8) (c.caller)).write64 (c.frame+16) (c.a.request)).write64 (c.frame+24) (c.a.topics)).write64 (c.frame+32) (c.a.cells)).write64 (c.frame+40) (c.a.source)).write64 (c.frame+48) (word c.a.q.input.length)).write64 (c.frame+56) (0)).write64 (c.frame+64) (-1)).write64 (c.frame+72) (c.a.q.defaultMs)) 0 (initial c.a.q) := by
  constructor
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+24) (.inr (.inr (.inr (.inl rfl)))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+16) (.inr (.inr (.inl rfl))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+8) (.inr (.inl rfl)) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+24) (.inr (.inr (.inr (.inl rfl)))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+16) (.inr (.inr (.inl rfl))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+24) (.inr (.inr (.inr (.inl rfl)))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [Args.cursor,show word 0 = 0#64 from rfl,BitVec.add_zero]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · intro h
    exact False.elim ((by decide : ¬(-1#64).toNat ≤ 256) h)
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · exact RandomBlock.store_load _ _ _

end Libp2p.CtlPrune.ARM64
