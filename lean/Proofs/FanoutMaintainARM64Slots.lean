import Proofs.FanoutMaintainARM64View
import Models.FanoutMaintainARM64Trace

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Slots (c : Call) (s : State) (m : Arm64.Memory) (d : Nat := deficit c.a.q) : Prop where
  fp : m.read64 (c.frame) = s.readReg64 .x29
  link : m.read64 (c.frame+8) = c.caller
  peers : m.read64 (c.frame+16) = c.a.peers
  column : m.read64 (c.frame+24) = c.a.column
  transfer : m.read64 (c.frame+32) = c.a.transfer
  list : m.read64 (c.frame+40) = c.a.list
  topic : m.read64 (c.frame+48) = c.a.topic
  drbg : m.read64 (c.frame+56) = c.a.drbg
  count : m.read64 (c.frame+64) = word c.a.q.count
  degree : m.read64 (c.frame+72) = word d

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
    covers c.frame 96 y := by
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

variable {d : Nat}

theorem Slots.keep (h : Slots c s m d)
    (f : ∀ a, savedSlot c a → Unchanged m n a 8) : Slots c s n d :=
  ⟨(f _ (.inl rfl)).whole.trans h.fp,
   (f _ (.inr (.inl rfl))).whole.trans h.link,
   (f _ (.inr (.inr (.inl rfl)))).whole.trans h.peers,
   (f _ (.inr (.inr (.inr (.inl rfl))))).whole.trans h.column,
   (f _ (.inr (.inr (.inr (.inr (.inl rfl)))))).whole.trans h.transfer,
   (f _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).whole.trans h.list,
   (f _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).whole.trans h.topic,
   (f _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).whole.trans h.drbg,
   (f _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).whole.trans h.count,
   (f _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))).whole.trans h.degree⟩

theorem Slots.edit (e : Boundary c s) (h : Slots c s m d) (w : c.a.edit x) (v : Word) :
    Slots c s (m.write64 x v) d :=
  h.keep fun _ k => keepStore m v fun a hx hy =>
    e.stackApart a (e.slot _ (savedLocal k) a hy) (Args.editData e.geometry w hx)

theorem Slots.temp (e : Boundary c s) (h : Slots c s m d) (w : c.localWord x)
    (off : ¬savedSlot c x) (v : Word) : Slots c s (m.write64 x v) d :=
  h.keep fun y k => keepStore m v (e.isolated x w y (savedLocal k) (by rintro rfl; exact off k)).flip

theorem Slots.scanned (e : Boundary c s) (h : Slots c s m d) (change : Except m n (Scanned c.a)) :
    Slots c s n d :=
  h.keep fun _ k => change.region fun a ha hscan =>
    e.stackApart a (e.slot _ (savedLocal k) a ha) (Args.writesData e.geometry hscan.writes)

theorem Slots.reordered (e : Boundary c s) (h : Slots c s m d)
    (change : ∀ a, covers c.frame 96 a → ¬Reordered c.a a → n.read8 a = m.read8 a) :
    Slots c s n d :=
  h.keep fun _ k a ha => change a (savedFrame k ha) fun hdraw =>
    e.stackApart a (e.slot _ (savedLocal k) a ha) (Args.writesData e.geometry hdraw.writes)

theorem temp80 (c : Call) : ¬savedSlot c (c.frame+80) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem temp88 (c : Call) : ¬savedSlot c (c.frame+88) := by
  simp [savedSlot,BitVec.sub_eq_add_neg]

theorem savedWords (e : Boundary c s) (m : Arm64.Memory) :
    Slots c s
      (((((((((((m).write64 (c.frame) (s.readReg64 .x29)).write64 (c.frame+8) (c.caller)).write64 (c.frame+16) (c.a.peers)).write64 (c.frame+24) (c.a.column)).write64 (c.frame+32) (c.a.transfer)).write64 (c.frame+40) (c.a.list)).write64 (c.frame+48) (c.a.topic)).write64 (c.frame+56) (c.a.drbg)).write64 (c.frame+64) (word c.a.q.count)).write64 (c.frame+72) (word c.a.q.degree)) c.a.q.degree := by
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
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  · exact RandomBlock.store_load _ _ _

theorem Slots.adjust (e : Boundary c s) (h : Slots c s m d) (amount : Nat) :
    Slots c s (m.write64 (c.frame+72) (word amount)) amount := by
  constructor
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame) (.inl rfl)
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.fp
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+8) (.inr (.inl rfl))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.link
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+16) (.inr (.inr (.inl rfl)))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.peers
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+24) (.inr (.inr (.inr (.inl rfl))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.column
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.transfer
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.list
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.topic
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.drbg
  · exact (keepStore m _ (e.isolated (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        (by simp [BitVec.sub_eq_add_neg])).flip).whole.trans h.count
  · exact RandomBlock.store_load _ _ _

end Libp2p.FanoutMaintain.ARM64
