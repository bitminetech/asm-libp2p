import Proofs.StreamQueueRISCV64Inspect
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



theorem withPrior (e : Boundary c p s) (f : Frame p c.changed (postAlloc c p s) t) :
    Frame p c.owned s t :=
  ((priorFrame e).weaken (priorOwned c)).trans (f.weaken (fun _ h => .inr h))

def marked (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (postAlloc c p s) (link c.state c.q) c.q.offset

def Prepared (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 24 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x12 = some c.src ∧ t.regs.get? .x13 = some c.q.offset ∧
  t.regs.get? .x14 = some (slot c.state c.q) ∧ t.regs.get? .x15 = some (word c.q.count) ∧
  t.regs.get? .x17 = some (word c.q.pending) ∧ t.mem = (marked c p s).mem ∧
  Frame p c.changed (postAlloc c p s) t

theorem headPath (e : Boundary c p s) (nz : c.q.offset ≠ 0) (nil : c.q.tail = none)
    (h : Inspected c p s t 20) : ∃ u, Segment c.base c.caller t (headTrace c) u ∧ Prepared c p s u := by
  obtain ⟨l20,sp,base,source,off,row,len,_,total,mem⟩ := h
  have edge : link c.state c.q = slot c.state c.q+88 := by
    simp [link,Request.link,nil,word,slot,BitVec.ofNat_add,BitVec.add_assoc]
  let m20 := t
  have f20 : Frame p c.changed (postAlloc c p s) m20 := (Frame.refl _ _ _).change mem
  have p20 : m20.regs.get? .x14 = some (slot c.state c.q) := row
  have v20 : m20.regs.get? .x13 = some (c.q.offset) := off
  have ok20 : c.writable (slot c.state c.q+88) := .inr ⟨nz,.inl edge.symm⟩
  let m21 := storeAdvanced p c.base 20 m20 (slot c.state c.q+88) (c.q.offset)
  obtain ⟨h20,st21⟩ := l20.store (ptr:=slot c.state c.q) (a:=slot c.state c.q+88) (word:=c.q.offset) e
    (.Regidx 13) (.Regidx 14) 88 rfl ok20 (e.access _ (.inr ok20)).1 rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p20)) (reg13 _ _ ((prepare_read (by decide)).trans v20))
  have f21 : Frame p c.changed (postAlloc c p s) m21 :=
    f20.trans ((writeFrame (v:=c.q.offset) e ok20 m20).weaken (fun _ h => .inr ⟨nz,.inl (by rw [edge]; exact h)⟩))
  have l21 : Live c p s m21 21 :=
    ⟨st21,(withPrior e f21).loaded e (fun _ h => h),(read_put _ _ _).trans (congrArg some (pc_next c.base 20 21 rfl))⟩
  have r20 : Recorded c (event c.base 20 (some (slot c.state c.q+88,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x14).map (fun x => (x + 88#64,8))) = _
    rw [p20]; rfl

  obtain ⟨h21,l24⟩ := l21.taken (j:=24) e (jump21 e l21)
  let m24 := redirect c.base 21 24 m21
  have r21 : Recorded c (event c.base 21) m21 m24 := h21.recorded rfl
  have same : m24.mem = (marked c p s).mem := by
    rw [marked,edge]; exact storeEq mem
  refine ⟨m24,r20 (r21 (.done _)),l24,?_,?_,?_,?_,?_,?_,?_,same,f21.change (by rfl)⟩
  all_goals simp (disch := decide) only [m24,m21,m20,redirected,store_other,sp,base,source,off,row,len,total]

theorem tailPath (e : Boundary c p s) (nz : c.q.offset ≠ 0) {z} (tail : c.q.tail = some z)
    (h : Inspected c p s t 22) :
    ∃ u, Segment c.base c.caller t (tailTrace c z) u ∧ Prepared c p s u := by
  obtain ⟨l22,sp,base,source,off,row,len,old,total,mem⟩ := h
  have edge : link c.state c.q = c.state+word z := by simp [link,Request.link,tail]
  rw [tail] at old
  change t.regs.get? .x16 = some (word z) at old
  let m22 := t
  have add22 := Observed.RISCV64.execute_add (prepared c.base 22 m22) _
    (.Regidx 16) (.Regidx 10) (.Regidx 16) (c.state) (word z)
    (reg10 _ _ ((prepare_read (by decide)).trans base))
    (reg16 _ _ ((prepare_read (by decide)).trans old)) (put16 _ _)
  let m23 := advanceRegister c.base 22 m22 .x16 (c.state+word z)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x16 (c.state+word z) rfl (by decide) rfl add22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have f23 : Frame p c.changed (postAlloc c p s) m23 := (Frame.refl _ _ _).change mem
  have p23 : m23.regs.get? .x16 = some (c.state+word z) := advance_known _ _ _ _ _ (by decide)
  have v23 : m23.regs.get? .x13 = some (c.q.offset) := by
    simp (disch := decide) only [m23,m22,advance_other,store_other,advance_known,redirected,proceeded,off]
  have ok23 : c.writable (c.state+word z) := .inr ⟨nz,.inl edge.symm⟩
  let m24 := storeAdvanced p c.base 23 m23 (c.state+word z) (c.q.offset)
  obtain ⟨h23,st24⟩ := l23.store (ptr:=c.state+word z) (a:=c.state+word z) (word:=c.q.offset) e
    (.Regidx 13) (.Regidx 16) 0 rfl ok23 (e.access _ (.inr ok23)).1 (BitVec.add_zero _)
    (reg16 _ _ ((prepare_read (by decide)).trans p23)) (reg13 _ _ ((prepare_read (by decide)).trans v23))
  have f24 : Frame p c.changed (postAlloc c p s) m24 :=
    f23.trans ((writeFrame (v:=c.q.offset) e ok23 m23).weaken (fun _ h => .inr ⟨nz,.inl (by rw [edge]; exact h)⟩))
  have l24 : Live c p s m24 24 :=
    ⟨st24,(withPrior e f24).loaded e (fun _ h => h),(read_put _ _ _).trans (congrArg some (pc_next c.base 23 24 rfl))⟩
  have r23 : Recorded c (event c.base 23 (some (c.state+word z,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x16).map (fun x => (x + 0#64,8))) = _
    rw [p23]; simp

  have same : m24.mem = (marked c p s).mem := by
    rw [marked,edge]; exact storeEq mem
  refine ⟨m24,r22 (r23 (.done _)),l24,?_,?_,?_,?_,?_,?_,?_,same,f24⟩
  all_goals simp (disch := decide) only [m24,m23,m22,advance_other,store_other,sp,base,source,off,row,len,total]

end Libp2p.StreamQueue.RISCV64
