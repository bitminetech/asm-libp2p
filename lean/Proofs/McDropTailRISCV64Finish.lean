import Requirements.McDropTailRISCV64Equal
import Proofs.McDropTailRISCV64Delete
import Proofs.McDropTailRISCV64Middle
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

def Final (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0 ∧
  t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem

theorem finish (e : Boundary c p s) (h : Resume c p s t) :
    ∃ u, Segment c.base c.caller t (lastTrace c) u ∧ Final c p s u ∧ Footprint c p s u := by
  obtain ⟨st,pc,sp,status,mem,f,lr⟩ := h
  let m23 := t
  have l23 : Live c p s t 23 := ⟨st,f.loaded e (fun _ x => x),pc⟩
  have p23 : m23.regs.get? .x2 = some (c.frame) := sp
  have ok23 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inr (.inr rfl))⟩
  let m24 := advanceRegister c.base 23 m23 .x1 (c.caller)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+24) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 24 .x1 id rfl ok23 (e.access _ (.inl ok23)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23)) lr write_x1 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+24,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p23]; rfl
  have sp24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,m23,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ex := execute_stack_adjust (prepared c.base 24 m24) c.frame 32
    ((prepare_read (by decide)).trans sp24)
  have adjust : c.frame + (32 : BitVec 12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [adjust] at ex
  let m25 := advanceRegister c.base 24 m24 .x2 (c.stack)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x2 (c.stack) rfl (by decide) rfl ex
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have link : m25.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m25,m24,advance_other,store_other,advance_known,jumped_read,redirected,proceeded]
  have prep : Stable p s (prepared c.base 25 m25) := l25.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 25 m25) c.caller (sequentialTarget c.base 25)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have r25 : Recorded c (event c.base 25) m25 (returns 25 c.base c.caller m25) :=
    Edge.recorded (l25.step e ret (read_put _ _ _)) rfl
  refine ⟨_,(r23 (r24 (r25 (.done _)))),⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_,?_,mem⟩,f⟩
  all_goals
    rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,e.stack,status]

theorem verified (e : Boundary c p s) : ∃ t, Run c s t ∧ Final c p s t ∧ Footprint c p s t := by
  by_cases nz : c.q.used = 0
  · obtain ⟨v,run,hv⟩ := empty e nz
    obtain ⟨u,last,out⟩ := finish e hv
    exact ⟨u,⟨v,by rw [if_pos nz]; exact run,last⟩,out⟩
  obtain ⟨x,r1,hx⟩ := first e nz
  obtain ⟨y,r2,hy⟩ := free e nz hx
  obtain ⟨z,r3,hz⟩ := middle e nz hy
  obtain ⟨v,r4,hv⟩ := delete e nz hz
  obtain ⟨u,last,out⟩ := finish e hv
  exact ⟨u,⟨v,by rw [if_neg nz]; exact ⟨x,y,z,r1,r2,r3,r4⟩,last⟩,out⟩

end Libp2p.McDropTail.RISCV64
