import Proofs.McDropTailRISCV64Count
noncomputable section
namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem dispatch (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : Retired c p s t) :
    ∃ u, Segment c.base c.caller t ((middleTrace c).drop 8) u ∧ ToDel c p s u := by
  obtain ⟨l17,sp,x,y,mem⟩ := h
  let m17 := t
  have f := (countFrame e).change mem
  have entries := (f.wordEq (e.afterCount _ (.inl rfl))).trans (e.data.2 nz).2.1
  have index := (f.wordEq (e.afterCount _ (.inr rfl))).trans (e.data.2 nz).2.2.1
  have p17 : m17.regs.get? .x10 = some (c.state) := x
  have ok17 : c.readable (c.state+1392) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  let m18 := advanceRegister c.base 17 m17 .x12 (word c.q.entries)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.state) (a:=c.state+1392) (word:=word c.q.entries) e
    (.Regidx 10) (.Regidx 12) 1392 .x12 id rfl ok17 (e.access _ (.inl ok17)).1 rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p17)) entries put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.state+1392,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x10).map (fun x => (x + (1392#64),8))) = _
    rw [p17]; rfl
  have arg : m18.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m18,m17,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,x]
  have ofs : m18.regs.get? .x12 = some (word c.q.entries) := advance_known _ _ _ _ _ (by decide)
  have add18 := Observed.RISCV64.execute_add (prepared c.base 18 m18) _
    (.Regidx 12) (.Regidx 10) (.Regidx 12) (c.state) (word c.q.entries)
    (reg10 _ _ ((prepare_read (by decide)).trans arg))
    (reg12 _ _ ((prepare_read (by decide)).trans ofs)) (put12 _ _)
  let m19 := advanceRegister c.base 18 m18 .x12 (table c.state c.q)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x12 (table c.state c.q) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19 : m19.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m19,m18,m17,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,x]
  have ok19 : c.readable (c.state+1408) 8 := ⟨rfl,.inr (.inr (.inr (.inr rfl)))⟩
  let m20 := advanceRegister c.base 19 m19 .x5 (word c.q.index)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.state) (a:=c.state+1408) (word:=word c.q.index) e
    (.Regidx 10) (.Regidx 5) 1408 .x5 id rfl ok19 (e.access _ (.inl ok19)).1 rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p19)) index put5 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.state+1408,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x10).map (fun x => (x + (1408#64),8))) = _
    rw [p19]; rfl
  have ptr : m20.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,x]
  have off : m20.regs.get? .x5 = some (word c.q.index) := advance_known _ _ _ _ _ (by decide)
  have add20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _
    (.Regidx 5) (.Regidx 10) (.Regidx 10) (c.state) (word c.q.index)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr))
    (reg5 _ _ ((prepare_read (by decide)).trans off)) (put10 _ _)
  let m21 := advanceRegister c.base 20 m20 .x10 (cells c.state c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x10 (cells c.state c.q) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have key : m21.regs.get? .x11 = some c.key := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,y]
  have inc := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _ (.Regidx 11) (.Regidx 11)
    8 c.key (reg11 _ _ ((prepare_read (by decide)).trans key)) (put11 _ _)
  let m22 := advanceRegister c.base 21 m21 .x11 (c.key+8)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x11 (c.key+8) rfl (by decide) rfl inc
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have next : sequentialTarget c.base 22 = c.del.caller := by
    change c.base + 88#64 + 4#64 = c.base + 92#64
    rw [BitVec.add_assoc];rfl
  have dest : sitePC c.base 22 + (-1480#21).signExtend 64 = c.del.base := by
    change c.base + 88#64 + (-1480#64) = c.base - 1392#64
    bv_omega
  let final := jumped c.base 22 m22 c.del.caller c.del.base
  obtain ⟨h22,st,pc,lr⟩ := l22.call e (-1480) _ _ rfl next dest (e.del nz).even
  have r22 : Recorded c (event c.base 22) m22 final := h22.recorded rfl
  refine ⟨final,(r17 (r18 (r19 (r20 (r21 (r22 (.done _))))))),st,pc,lr,?_,?_,?_,?_,mem⟩
  all_goals simp (disch := decide) only [final,m22,m21,m20,m19,m18,m17,jumped_read,advance_other,advance_known,sp,Call.del]

theorem middle (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : AfterFree c p s t) :
    ∃ u, Segment c.base c.caller t (middleTrace c) u ∧ ToDel c p s u := by
  obtain ⟨_,r,h1⟩ := clearRow e nz h
  obtain ⟨_,v,h2⟩ := decrement e nz h1
  obtain ⟨_,w,h3⟩ := dispatch e nz h2
  exact ⟨_,r.append (v.append w),h3⟩

end Libp2p.McDropTail.RISCV64
