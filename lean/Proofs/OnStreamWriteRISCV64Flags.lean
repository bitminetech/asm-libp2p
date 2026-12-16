import Proofs.OnStreamWriteRISCV64Lookup
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

def flagsPath (c : Call) : List Observation :=
  [event c.base 10 (some (c.frame+16,8)),
   event c.base 11 (some (c.frame+24,8)),
   event c.base 12,
   event c.base 13 (some (c.state+word (selected c.q)+24,8)),
   event c.base 14,
   event c.base 15]

theorem testFlags (e : Boundary c p s) (l10 : Live c p s t 10) (sp : t.regs.get? .x2 = some c.frame)
    (val : t.regs.get? .x13 = some (word (selected c.q))) (check : CheckMem c p s t) (nz : selected c.q ≠ 0) :
    ∃ u, SegmentAt c t (flagsPath c) u ∧ Live c p s u (if inactive c.q ≠ 0 then 35 else 16) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x13 = some (c.state+word (selected c.q)) := by
  let m10 := t
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have ok10 : c.readable (c.frame+16) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read10 : loadWord p m10 (c.frame+16) = c.state := by
    exact keep16 e (checkRest check)
  let m11 := advanceRegister c.base 10 m10 .x10 (c.state)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok10 (alignRead e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put10 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr10]; rfl
  have ptr11 : m11.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have ok11 : c.readable (c.frame+24) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read11 : loadWord p m11 (c.frame+24) = c.request := by
    exact keep24 e (checkRest check)
  let m12 := advanceRegister c.base 11 m11 .x11 (c.request)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok11 (alignRead e ok11) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put11 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+24,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr11]; rfl
  have lhs12 : m12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have rhs12 : m12.regs.get? .x13 = some (word (selected c.q)) := by
    simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs12)) (reg13 _ _ ((prepare_read (by decide)).trans rhs12)) (put13 _ _)
  let m13 := advanceRegister c.base 12 m12 .x13 (c.state+word (selected c.q))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x13 (c.state+word (selected c.q)) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have ptr13 : m13.regs.get? .x13 = some (c.state+word (selected c.q)) := by
    simp (disch := decide) only [m13,m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have ok13 : c.readable (c.state+word (selected c.q)+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read13 : loadWord p m13 (c.state+word (selected c.q)+24) = flags c.q := by
    have lim := slotRange e.valid nz
    have f := e.stateWords (selected c.q+24) (by omega)
    rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at f
    exact (readField e (checkWork e check) (.inr (.inr (.inl rfl)))).trans f
  let m14 := advanceRegister c.base 13 m13 .x14 (flags c.q)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.state+word (selected c.q)) (a:=c.state+word (selected c.q)+24) (word:=flags c.q) e
    (.Regidx 13) (.Regidx 14) 24 .x14 id rfl ok13 (alignRead e ok13) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr13))
    read13 put14 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.state+word (selected c.q)+24,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x13).map (fun y => (y + (24#64),8))) = _
    rw [ptr13]; rfl
  have src14 : m14.regs.get? .x14 = some (flags c.q) := by
    simp (disch := decide) only [m14,m13,m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
  have ex14 := ShellSize.RISCV64.execute_andi (prepared c.base 14 m14) _ (.Regidx 14) (.Regidx 14) 40 _
    (reg14 _ _ ((prepare_read (by decide)).trans src14)) (put14 _ _)
  let m15 := advanceRegister c.base 14 m14 .x14 (flags c.q &&& 40)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (flags c.q &&& 40) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have branchVal15 : m15.regs.get? .x14 = some (inactive c.q) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]
    rfl
  let m16 := go c.base 15 35 m15 (inactive c.q ≠ 0)
  obtain ⟨h15,l16⟩ := l15.choose (j:=35) (k:=16) e rfl (inactive c.q ≠ 0)
    (branch15 e l15 branchVal15)
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r10 (r11 (r12 (r13 (r14 (r15 (.done _)))))),l16,(go_mem _ _ _ _ _).trans rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m16,m15,m14,m13,m12,m11,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m10,sp,val]

end Libp2p.OnStreamWrite.RISCV64
