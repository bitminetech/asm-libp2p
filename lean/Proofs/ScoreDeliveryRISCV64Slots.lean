import Proofs.ScoreDeliveryRISCV64Delta
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def Slots (c : Call) (p : Mapping) (t : Machine) (mask : Word) :=
  loadWord p t c.frame = c.caller ∧ loadWord p t (c.frame+8) = cell c.state c.q ∧
  loadWord p t (c.frame+16) = topicSlot c.state c.q ∧ loadWord p t (c.frame+24) = mask ∧
  loadWord p t (c.frame+48) = 1 ∧ loadWord p t (topicSlot c.state c.q+368) = c.q.firstCap ∧
  loadWord p t (topicSlot c.state c.q+400) = c.q.meshCap

variable {mask : Word}

theorem Slots.same (h : Slots c p t mask) (eq : u.mem = t.mem) : Slots c p u mask := by
  unfold Slots
  rw [sameRead p eq]
  exact h

theorem Slots.store (e : Boundary c p s) (h : Slots c p t mask) {a : Word}
    (ok : a = c.frame+32 ∨ a = c.frame+40 ∨ c.counter a) (v : Word) :
    Slots c p (storeWord p t a v) mask := by
  have w : c.writable a := by
    rcases ok with rfl | rfl | ctr
    · exact (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    · exact .inr ctr
  obtain ⟨a0,a8,a16,a24,a48,cap1,cap2⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine (away e w (canRead (.inl (.inl rfl))) ?_ v).trans a0
    rcases ok with rfl | rfl | ctr
    · bv_omega
    · bv_omega
    · exact apart e ctr (.inl rfl)
  · refine (away e w (canRead (.inl (.inr (.inl rfl)))) ?_ v).trans a8
    rcases ok with rfl | rfl | ctr
    · bv_omega
    · bv_omega
    · exact apart e ctr (.inr (.inl rfl))
  · refine (away e w (canRead (.inl (.inr (.inr (.inl rfl))))) ?_ v).trans a16
    rcases ok with rfl | rfl | ctr
    · bv_omega
    · bv_omega
    · exact apart e ctr (.inr (.inr (.inl rfl)))
  · refine (away e w (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))) ?_ v).trans a24
    rcases ok with rfl | rfl | ctr
    · bv_omega
    · bv_omega
    · exact apart e ctr (.inr (.inr (.inr (.inl rfl))))
  · refine (away e w (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) ?_ v).trans a48
    rcases ok with rfl | rfl | ctr
    · bv_omega
    · bv_omega
    · exact apart e ctr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  · exact (away e w ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w).1 v).trans cap1
  · exact (away e w ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w).2 v).trans cap2

theorem Slots.clear (e : Boundary c p s) (h : Slots c p t mask) :
    Slots c p (storeWord p t (c.frame+24) 0) 0 := by
  have w : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  obtain ⟨a0,a8,a16,_,a48,cap1,cap2⟩ := h
  refine ⟨?_,?_,?_,latest e _ w _,?_,?_,?_⟩
  · exact (away e w (canRead (.inl (.inl rfl))) (by bv_omega) _).trans a0
  · exact (away e w (canRead (.inl (.inr (.inl rfl)))) (by bv_omega) _).trans a8
  · exact (away e w (canRead (.inl (.inr (.inr (.inl rfl))))) (by bv_omega) _).trans a16
  · exact (away e w (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) (by bv_omega) _).trans a48
  · exact (away e w ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w).1 _).trans cap1
  · exact (away e w ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w).2 _).trans cap2

def saved (c : Call) (p : Mapping) (s : Machine) :=
  (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p s (c.frame) c.caller) (c.frame+8) (cell c.state c.q)) (c.frame+16) (topicSlot c.state c.q)) (c.frame+24) (c.q.membership &&& 2)) (c.frame+48) 1)

theorem savedFrame (e : Boundary c p s) : Frame c p s (saved c p s) := by
  have start : Frame c p s s := Delta.refl _ _ _
  have d0 := Frame.word e start (.inl rfl) c.caller
  have d8 := Frame.word e d0 (.inr (.inl rfl)) (cell c.state c.q)
  have d16 := Frame.word e d8 (.inr (.inr (.inl rfl))) (topicSlot c.state c.q)
  have d24 := Frame.word e d16 (.inr (.inr (.inr (.inl rfl)))) (c.q.membership &&& 2)
  have d48 := Frame.word e d24 (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) 1

  exact d48

theorem savedSlots (e : Boundary c p s) : Slots c p (saved c p s) (c.q.membership &&& 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cap1,_,cap2⟩ := e.inputs
  have w0 : c.writable (c.frame) := (.inl (.inl rfl))
  have w8 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  have w16 : c.writable (c.frame+16) := (.inl (.inr (.inr (.inl rfl))))
  have w24 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  have w48 : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  unfold Slots saved
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [away e w48 (canRead w0) (by bv_omega)]
    rw [away e w24 (canRead w0) (by bv_omega)]
    rw [away e w16 (canRead w0) (by bv_omega)]
    rw [away e w8 (canRead w0) (by bv_omega)]
    exact latest e _ w0 _
  · rw [away e w48 (canRead w8) (by bv_omega)]
    rw [away e w24 (canRead w8) (by bv_omega)]
    rw [away e w16 (canRead w8) (by bv_omega)]
    exact latest e _ w8 _
  · rw [away e w48 (canRead w16) (by bv_omega)]
    rw [away e w24 (canRead w16) (by bv_omega)]
    exact latest e _ w16 _
  · rw [away e w48 (canRead w24) (by bv_omega)]
    exact latest e _ w24 _
  · exact latest e _ w48 _
  · rw [away e w48 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w48).1]
    rw [away e w24 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w24).1]
    rw [away e w16 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w16).1]
    rw [away e w8 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w8).1]
    rw [away e w0 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩ (e.limits _ w0).1]
    exact cap1
  · rw [away e w48 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w48).2]
    rw [away e w24 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w24).2]
    rw [away e w16 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w16).2]
    rw [away e w8 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w8).2]
    rw [away e w0 ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩ (e.limits _ w0).2]
    exact cap2

end Libp2p.ScoreDelivery.RISCV64
