import Proofs.StreamQueueRISCV64Success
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

def Final (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some (status c.q) ∧
  t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem

theorem finish (e : Boundary c p s) (h : Resume c p s t) :
    ∃ u, Segment c.base c.caller t (endTrace c) u ∧ Final c p s u ∧ Footprint c p s u := by
  obtain ⟨st,pc,sp,status,mem,f,lr⟩ := h
  let m38 := t
  have l38 : Live c p s t 38 := ⟨st,f.loaded e (fun _ x => x),pc⟩
  have p38 : m38.regs.get? .x2 = some (c.frame) := sp
  have ok38 : c.readable (c.frame+24) 8 := .inl ⟨rfl,.inl (.inr (.inr (.inr rfl)))⟩
  let m39 := advanceRegister c.base 38 m38 .x1 (c.caller)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.frame) (a:=c.frame+24) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 24 .x1 id rfl ok38 (e.access _ (.inl ok38)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p38)) lr write_x1 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+24,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p38]; rfl
  have sp39 : m39.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m39,m38,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ex := execute_stack_adjust (prepared c.base 39 m39) c.frame 32
    ((prepare_read (by decide)).trans sp39)
  have adjust : c.frame + (32 : BitVec 12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [adjust] at ex
  let m40 := advanceRegister c.base 39 m39 .x2 (c.stack)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x2 (c.stack) rfl (by decide) rfl ex
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have link : m40.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m40,m39,advance_other,store_other,advance_known,jumped_read,redirected,proceeded]
  have prep : Stable p s (prepared c.base 40 m40) := l40.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 40 m40) c.caller (sequentialTarget c.base 40)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have r40 : Recorded c (event c.base 40) m40 (returns 40 c.base c.caller m40) :=
    Edge.recorded (l40.step e ret (read_put _ _ _)) rfl
  refine ⟨_,(r38 (r39 (r40 (.done _)))),⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_,?_,mem⟩,f⟩
  all_goals
    rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
    simp (disch := decide) only [m40,m39,m38,advance_other,advance_known,e.stack,status]

theorem verified (e : Boundary c p s) : ∃ t, Run c s t ∧ Final c p s t ∧ Footprint c p s t := by
  by_cases nz : c.q.count = 0
  · obtain ⟨v,run,hv⟩ := empty e nz
    obtain ⟨u,last,out⟩ := finish e hv
    exact ⟨u,⟨v,by rw [if_pos nz]; exact run,last⟩,out⟩
  obtain ⟨x,r1,hx⟩ := first e nz
  obtain ⟨y,r2,hy⟩ := alloc e nz hx
  obtain ⟨v,r3,hv⟩ := middle e nz hy
  obtain ⟨u,last,out⟩ := finish e hv
  exact ⟨u,⟨v,by rw [if_neg nz]; exact ⟨x,y,r1,r2,r3⟩,last⟩,out⟩

end Libp2p.StreamQueue.RISCV64
