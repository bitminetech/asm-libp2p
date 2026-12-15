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

theorem runSelect (e : Boundary c p s) (lo : 6 ≤ k) (hi : k ≤ c.q.top) (yes : fits c.q k)
    (h : Sizing c p s t k) :
    ∃ u, Segment c.base c.caller t (record c (.ready k)) u ∧ Seeking c p s u k k ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.ready k))).mem := by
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
  have test7 : ((word c.q.bytes).toNat ≤ (word (2^k)-16).toNat) := (fitsBit e.valid lo hi).mpr yes
  dsimp only at ex7
  erw [if_pos test7] at ex7
  let t3 := redirect c.base 7 12 t2
  obtain ⟨h7,l3⟩ := l2.taken (j:=12) e ex7
  have edge7 : Recorded c (event c.base 7) t2 t3 := h7.recorded rfl
  have at3_14 : t3.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_14
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 t3) _ (.Regidx 14) (.Regidx 11) (0) (word (2^k)) (reg14 _ _ ((prepare_read (by decide)).trans at3_14)) (put11 _ _)
  have value12 : (word (2^k)) + sign_extend (m:=64) (0#12) = word (2^k) := BitVec.add_zero _
  erw [value12] at ex12
  let t4 := advanceRegister c.base 12 t3 .x11 (word (2^k))
  obtain ⟨h12,l4⟩ := l3.writeReg (j:=13) e .x11 (word (2^k)) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t3 t4 := h12.recorded rfl
  have at4_11 : t4.regs.get? .x11 = some (word (2^k)) := advance_known _ _ _ _ _ (by decide)
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 t4) _ (.Regidx 0) (.Regidx 7) (-1) (0#64) rfl (put7 _ _)
  have value13 : (0#64) + sign_extend (m:=64) (-1#12) = nilLink := by decide +kernel
  erw [value13] at ex13
  let t5 := advanceRegister c.base 13 t4 .x7 (nilLink)
  obtain ⟨h13,l5⟩ := l4.writeReg (j:=14) e .x7 (nilLink) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t4 t5 := h13.recorded rfl
  have at5_7 : t5.regs.get? .x7 = some (nilLink) := advance_known _ _ _ _ _ (by decide)
  have at5_10 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have at5_11 : t5.regs.get? .x11 = some (word (2^k)) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact at4_11
  have at5_13 : t5.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  have at5_14 : t5.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact at3_14
  have at5_15 : t5.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.hd
  have at5_16 : t5.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have at5_12 : t5.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  exact ⟨t5,edge5 (edge6 (edge7 (edge12 (edge13 (.done _))))),⟨⟨l5,at5_10,at5_11,at5_13,at5_14,at5_15,at5_16⟩,at5_12,at5_7,h.mem⟩,rfl⟩

end Libp2p.HeapAlloc.RISCV64
