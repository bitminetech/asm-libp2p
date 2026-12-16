import Proofs.StreamQueueRISCV64Loop
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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



open MsPut.RISCV64 (writeByte)

theorem success (e : Boundary c p s) (len : c.q.count ≠ 0) (nz : c.q.offset ≠ 0)
    {a d} (h : Held c p s t 35 a d 0)
    (mem : t.mem = (emit (writeByte p) (dst c.state c.q) (linked c p s) c.q.bytes).mem) :
    ∃ u, Segment c.base c.caller t (okTrace c) u ∧ Resume c p s u := by
  let m35 := t
  have l35 : Live c p s m35 35 := h.live
  have sp : m35.regs.get? .x2 = some c.frame := h.sp
  have frame := withPrior e h.delta
  have back := (stackKeep e (a:=c.frame+24) (.inr (.inr (.inr rfl))) h.delta).trans
    (spilled (t:=postAlloc c p s) e rfl).2.2.2
  have ex := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  let m36 := advanceRegister c.base 35 m35 .x10 (0#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x10 (0#64) rfl (by decide) rfl ex
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  obtain ⟨h36,l38⟩ := l36.taken (j:=38) e (jump36 e l36)
  let m38 := redirect c.base 36 38 m36
  have r36 : Recorded c (event c.base 36) m36 m38 := h36.recorded rfl
  have last : Segment c.base c.caller m35 [event c.base 35,event c.base 36] m38 := r35 (r36 (.done _))
  refine ⟨m38,last,l38.stable,l38.pc,?_,?_,?_,frame.change (u:=m38) rfl,back⟩
  · simp (disch := decide) only [m38,m36,redirected,advance_other,sp]
  · simp (disch := decide) only [m38,m36,redirected,advance_known]; rw [status,if_neg len,if_neg nz]; rfl
  · rw [result,if_neg len,reference,if_neg len]
    dsimp only
    rw [if_neg nz]; exact mem

theorem attach (e : Boundary c p s) (nz : c.q.offset ≠ 0)
    (h : Inspected c p s t (if c.q.tail = none then 20 else 22)) :
    ∃ u, Segment c.base c.caller t (attachTrace c) u ∧ Prepared c p s u := by
  cases tail : c.q.tail with
  | none =>
    rw [if_pos tail] at h
    rw [attachTrace,tail]
    exact headPath e nz tail h
  | some z =>
    rw [if_neg (by simp [tail])] at h
    rw [attachTrace,tail]
    exact tailPath e nz tail h

theorem middle (e : Boundary c p s) (len : c.q.count ≠ 0) (h : AfterAlloc c p s t) :
    ∃ u, Segment c.base c.caller t (middleTrace c) u ∧ Resume c p s u := by
  obtain ⟨v,start,hv⟩ := check e h
  rw [middleTrace]
  by_cases zero : c.q.offset = 0
  · rw [if_pos zero] at hv ⊢
    obtain ⟨u,path,last⟩ := failed e len zero hv.1 hv.2.1 hv.2.2
    exact ⟨u,start.append path,last⟩
  rw [if_neg zero] at hv ⊢
  obtain ⟨w,step,hw⟩ := inspect e hv
  obtain ⟨x,edge,hx⟩ := attach e zero hw
  obtain ⟨y,last,hy,mem⟩ := commit e zero hx
  have ht : Held c p s y (nextIndex c.q.count) c.src (dst c.state c.q) (word c.q.count) := by
    rw [nextIndex,if_neg len]; exact hy
  have fit := e.valid.heap.request
  rw [e.valid.count] at fit
  obtain ⟨z,body,hz,m⟩ := copyAll e c.q.bytes c.src (dst c.state c.q) fit ht
    (fun i hi => ⟨i,hi,rfl⟩) e.bytes (fun i hi => ⟨zero,i,hi,rfl⟩)
  obtain ⟨u,path,final⟩ := success e len zero hz (m.trans (emitEq _ _ _ mem))
  exact ⟨u,start.append ((((step.append edge).append last).append body).append path),final⟩

end Libp2p.StreamQueue.RISCV64
