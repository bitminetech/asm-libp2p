import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runGrow (e : Boundary c p s) (lo : 6 ≤ k) (hi : k ≤ c.q.top) (no : ¬fits c.q k)
    (h : Sizing c p s t k) :
    ∃ u, Segment c.base c.caller t (record c (.grow k)) u ∧ Sizing c p s u (k+1) ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.grow k))).mem := by
  let t0 := t
  have l0 := h.live
  have ex5 := branch5 e l0 h.cap h.width
  have test5 : ¬((word c.q.capacity).toNat < (word (2^k)).toNat) := Nat.not_lt.mpr (atCapacity e.valid hi)
  dsimp only at ex5
  erw [if_neg test5] at ex5
  let t1 := proceed c.base 5 t0
  obtain ⟨h5,l1⟩ := l0.fall (j:=6) e rfl ex5
  have edge5 : Recorded c (event c.base 5) t0 t1 := h5.recorded rfl
  have at1_14 : t1.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 6 t1) _ (.Regidx 14) (.Regidx 17) (-16) (word (2^k)) (reg14 _ _ ((prepare_read (by decide)).trans at1_14)) (put17 _ _)
  have value6 : (word (2^k)) + sign_extend (m:=64) (-16#12) = word (2^k)-16 := by rw [BitVec.sub_eq_add_neg]; rfl
  erw [value6] at ex6
  let t2 := advanceRegister c.base 6 t1 .x17 (word (2^k)-16)
  obtain ⟨h6,l2⟩ := l1.writeReg (j:=7) e .x17 (word (2^k)-16) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t1 t2 := h6.recorded rfl
  have at2_17 : t2.regs.get? .x17 = some (word (2^k)-16) := advance_known _ _ _ _ _ (by decide)
  have at2_11 : t2.regs.get? .x11 = some (word c.q.bytes) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.req
  have ex7 := branch7 e l2 at2_17 at2_11
  have test7 : ¬((word c.q.bytes).toNat ≤ (word (2^k)-16).toNat) := mt (fitsBit e.valid lo hi).mp no
  dsimp only at ex7
  erw [if_neg test7] at ex7
  let t3 := proceed c.base 7 t2
  obtain ⟨h7,l3⟩ := l2.fall (j:=8) e rfl ex7
  have edge7 : Recorded c (event c.base 7) t2 t3 := h7.recorded rfl
  have at3_13 : t3.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 t3) _ (.Regidx 13) (.Regidx 13) (1) (word k) (reg13 _ _ ((prepare_read (by decide)).trans at3_13)) (put13 _ _)
  have value8 : (word k) + sign_extend (m:=64) (1#12) = word (k+1) := (BitVec.ofNat_add ..).symm
  erw [value8] at ex8
  let t4 := advanceRegister c.base 8 t3 .x13 (word (k+1))
  obtain ⟨h8,l4⟩ := l3.writeReg (j:=9) e .x13 (word (k+1)) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t3 t4 := h8.recorded rfl
  have at4_13 : t4.regs.get? .x13 = some (word (k+1)) := advance_known _ _ _ _ _ (by decide)
  have at4_14 : t4.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_14
  have ex9 := Observed.RISCV64.execute_add (prepared c.base 9 t4) _ (.Regidx 14) (.Regidx 14) (.Regidx 14)
    (word (2^k)) (word (2^k)) (reg14 _ _ ((prepare_read (by decide)).trans at4_14)) (reg14 _ _ ((prepare_read (by decide)).trans at4_14)) (put14 _ _)
  have value9 : (word (2^k)) + (word (2^k)) = word (2^(k+1)) := nextWidth k
  erw [value9] at ex9
  let t5 := advanceRegister c.base 9 t4 .x14 (word (2^(k+1)))
  obtain ⟨h9,l5⟩ := l4.writeReg (j:=10) e .x14 (word (2^(k+1))) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t4 t5 := h9.recorded rfl
  have at5_14 : t5.regs.get? .x14 = some (word (2^(k+1))) := advance_known _ _ _ _ _ (by decide)
  have at5_15 : t5.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.hd
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 10 t5) _ (.Regidx 15) (.Regidx 15) (8) (c.state+word (head k)) (reg15 _ _ ((prepare_read (by decide)).trans at5_15)) (put15 _ _)
  have value10 : (c.state+word (head k)) + sign_extend (m:=64) (8#12) = c.state+word (head (k+1)) := by rw [BitVec.add_assoc,←nextHead];rfl
  erw [value10] at ex10
  let t6 := advanceRegister c.base 10 t5 .x15 (c.state+word (head (k+1)))
  obtain ⟨h10,l6⟩ := l5.writeReg (j:=11) e .x15 (c.state+word (head (k+1))) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t5 t6 := h10.recorded rfl
  have at6_15 : t6.regs.get? .x15 = some (c.state+word (head (k+1))) := advance_known _ _ _ _ _ (by decide)
  let t7 := redirect c.base 11 5 t6
  obtain ⟨h11,l7⟩ := l6.taken (j:=5) e (jump11 e l6)
  have edge11 : Recorded c (event c.base 11) t6 t7 := h11.recorded rfl
  have at7_10 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have at7_11 : t7.regs.get? .x11 = some (word c.q.bytes) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_11
  have at7_13 : t7.regs.get? .x13 = some (word (k+1)) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact at4_13
  have at7_14 : t7.regs.get? .x14 = some (word (2^(k+1))) := by
    simp (disch := decide) only [t7,t6,advance_other,proceeded,redirected,store_other]
    exact at5_14
  have at7_15 : t7.regs.get? .x15 = some (c.state+word (head (k+1))) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact at6_15
  have at7_16 : t7.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have at7_12 : t7.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  exact ⟨t7,edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (.done _))))))),⟨⟨l7,at7_10,at7_11,at7_13,at7_14,at7_15,at7_16⟩,at7_12,h.mem⟩,rfl⟩

end Libp2p.HeapAlloc.RISCV64
