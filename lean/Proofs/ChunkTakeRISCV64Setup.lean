import Proofs.ChunkTakeRISCV64Start
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem clampCount (e : Boundary c p s)
    (h : Probe c p s t (if remaining c.q < c.q.limit then 10 else 9)) :
    ∃ u, Segment c.base c.caller t (if remaining c.q < c.q.limit then [] else clamp c) u ∧ Ready c p s u := by
  by_cases lt : remaining c.q < c.q.limit
  · rw [if_pos lt] at h ⊢
    exact ⟨t,.done _,h.live,h.st,h.arg,h.sp,h.ch,h.len,h.sent,h.out,by rw [count,if_pos lt]; exact h.left,h.mem⟩
  rw [if_neg lt] at h ⊢
  let m9 := t
  obtain ⟨l9,st,arg,sp,ch,len,sent,out,left,lim,mem⟩ := h
  have add9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _
    (.Regidx 5) (.Regidx 17) (0) (c.q.limit) (reg5 _ _ ((prepare_read (by decide)).trans lim)) (put17 _ _)
  rw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] at add9
  let m10 := advanceRegister c.base 9 m9 .x17 (c.q.limit)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x17 (c.q.limit) rfl (by decide) rfl add9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,r9 ( .done _),⟨l10,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m10,go_other,proceeded,redirected,advance_other,store_other,advance_known,m9,st,arg,sp,ch,len,sent,out,count,if_neg lt]

theorem setup (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (prepareCopy c) u ∧
      Held c p s u c.src c.dst (count c.q).toNat (spills c p s) := by
  let m10 := t
  obtain ⟨l10,st,arg,sp,ch,len,sent,out,amount,mem⟩ := h

  have shift := (requestWord e ((spillDelta e).widen workOwned) (.inr (.inr rfl))).trans e.inputs.shift
  have step : loadWord p t (c.input+24) = word c.q.shift := by rw [sameRead p mem]; exact shift
  have p10 : m10.regs.get? .x11 = some (c.input) := arg
  have ok10 : c.readable (c.input+24) 8 := ⟨rfl,(.inr (.inr (.inr rfl)))⟩
  let m11 := advanceRegister c.base 10 m10 .x5 (word c.q.shift)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.input) (a:=c.input+24) (word:=word c.q.shift) e
    (.Regidx 11) (.Regidx 5) 24 .x5 id rfl ok10 (alignRead e ok10) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p10)) step put5 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.input+24,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [p10]; rfl
  have dest11 : m11.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [m11,go_other,proceeded,redirected,advance_other,store_other,advance_known,m10,out]
  have v11 : m11.regs.get? .x5 = some (word c.q.shift) := advance_known _ _ _ _ _ (by decide)
  have add11 := Observed.RISCV64.execute_add (prepared c.base 11 m11) _
    (.Regidx 5) (.Regidx 12) (.Regidx 12) (c.output) (word c.q.shift)
    (reg12 _ _ ((prepare_read (by decide)).trans dest11))
    (reg5 _ _ ((prepare_read (by decide)).trans v11)) (put12 _ _)
  let m12 := advanceRegister c.base 11 m11 .x12 (c.dst)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x12 (c.dst) rfl (by decide) rfl add11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have v12 : m12.regs.get? .x14 = some (chunk c.state c.q) := by
    simp (disch := decide) only [m12,m11,go_other,proceeded,redirected,advance_other,store_other,advance_known,m10,ch]
  have add12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _
    (.Regidx 14) (.Regidx 13) (24) (chunk c.state c.q) (reg14 _ _ ((prepare_read (by decide)).trans v12)) (put13 _ _)
  let m13 := advanceRegister c.base 12 m12 .x13 (chunk c.state c.q+24)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x13 (chunk c.state c.q+24) rfl (by decide) rfl add12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have v13 : m13.regs.get? .x13 = some (chunk c.state c.q+24) := advance_known _ _ _ _ _ (by decide)
  have sent13 : m13.regs.get? .x16 = some (c.q.sent) := by
    simp (disch := decide) only [m13,m12,m11,go_other,proceeded,redirected,advance_other,store_other,advance_known,m10,sent]
  have add13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _
    (.Regidx 16) (.Regidx 13) (.Regidx 13) (chunk c.state c.q+24) (c.q.sent)
    (reg13 _ _ ((prepare_read (by decide)).trans v13))
    (reg16 _ _ ((prepare_read (by decide)).trans sent13)) (put13 _ _)
  let m14 := advanceRegister c.base 13 m13 .x13 (c.src)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x13 (c.src) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have v14 : m14.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m14,m13,m12,m11,go_other,proceeded,redirected,advance_other,store_other,advance_known,m10,amount]
  have add14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _
    (.Regidx 17) (.Regidx 5) (0) (count c.q) (reg17 _ _ ((prepare_read (by decide)).trans v14)) (put5 _ _)
  rw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] at add14
  let m15 := advanceRegister c.base 14 m14 .x5 (count c.q)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (count c.q) rfl (by decide) rfl add14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  refine ⟨m15,r10 ( r11 ( r12 ( r13 ( r14 ( .done _))))),⟨l15,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m15,m14,m13,m12,m11,go_other,proceeded,redirected,advance_other,store_other,advance_known,m10,st,arg,sp,ch,len,sent,amount,word,HeapFree.word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Libp2p.ChunkTake.RISCV64
