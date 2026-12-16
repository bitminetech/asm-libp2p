import Proofs.McShiftRISCV64Safety
import Proofs.McShiftRISCV64Restore
import Proofs.McShiftRISCV64Timed
import Proofs.McShiftRISCV64Counted
noncomputable section
namespace Libp2p.McShift.RISCV64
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



def Final (c : Call) (p : Mapping) (s u m : Machine) :=
  Stable p s u ∧ u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
  u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = m.mem

theorem close {m : Machine} (e : Boundary c p s) (h : Ready c p s t 32 m)
    (st : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ Final c p s u m ∧ Saved c p s u := by
  have link : loadWord p t c.frame = c.caller := by
    rw [sameRead p h.mem]; exact pop0 e st
  obtain ⟨u,last,stable,pc,stack,ra,status,out⟩ := restore e h link
  exact ⟨u,last,⟨stable,pc,stack,ra,status,out.trans h.mem⟩,Delta.same st (out.trans h.mem)⟩

theorem execute {m : Machine} {xs : List Row} (e : Boundary c p s)
    (v : ValidRows c.q.cfg xs) (data : RowsAt c p s xs m)
    (st : Saved c p s m) (h : Ready c p s t 3 m) :
    ∃ u, Loop c xs t u ∧ Final c p s u (finish c p xs m) ∧ Saved c p s u ∧ Budget c xs := by
  induction xs generalizing t m with
  | nil =>
    change loadWord p m c.count = 0 at data
    obtain ⟨w,run,hw,_⟩ := counted e h st data
    change Ready c p s w 32 m at hw
    obtain ⟨u,last,fin,saved⟩ := close e hw st
    exact ⟨u,by rw [Loop]; exact ⟨w,run,last⟩,fin,saved,baseBudget c⟩
  | cons x xs ih =>
    rw [ValidRows] at v
    rw [RowsAt] at data
    obtain ⟨valid,rest⟩ := v
    obtain ⟨num,fields,stamp,member,nested⟩ := data
    have nz : word (xs.length+1) ≠ 0#64 := by
      have used : xs.length + 1 ≤ c.q.cfg.capacity := valid.used
      have upper := valid.upper
      unfold McArgs.maxCapacity at upper
      unfold word
      bv_omega
    obtain ⟨a,first,ha,params,reg⟩ := counted e h st num
    rw [if_neg nz] at ha
    obtain ⟨w,clock,hw,args⟩ := timed e ha params valid reg fields stamp member
    simp only [Loop,finish,reference]
    by_cases expiredNow : expired c.q.cfg x = true
    · have cmp : ¬c.q.cfg.now < x.stamp + c.q.cfg.ttl := by
        simp only [expired,decide_eq_true_eq] at expiredNow
        bv_omega
      rw [if_neg cmp] at hw
      obtain tail := rest expiredNow
      obtain ⟨payload,layout,inc,next⟩ := nested expiredNow
      obtain ⟨d,send,hd⟩ := called e hw args member payload
      have entry := layout d hd.stable hd.pc hd.link hd.sp hd.state hd.input hd.mem
      obtain ⟨y,drop,fin,foot⟩ := McDropTail.RISCV64.verified entry
      obtain ⟨hy,st'⟩ := resume e hd st inc fin foot
      obtain ⟨z,back,hz⟩ := again e hy
      obtain ⟨u,run,pf,saved,budget⟩ := ih tail next st' hz
      simp only [if_pos expiredNow]
      exact ⟨u,⟨a,w,first,clock,d,y,z,send,drop,back,run⟩,pf,saved,nextBudget member valid entry expiredNow budget⟩
    · have cmp : c.q.cfg.now < x.stamp + c.q.cfg.ttl := by
        simp only [expired,decide_eq_true_eq] at expiredNow
        bv_omega
      rw [if_pos cmp] at hw
      obtain ⟨u,last,fin,saved⟩ := close e hw st
      simp only [if_neg expiredNow]
      exact ⟨u,⟨a,w,first,clock,last⟩,fin,saved,freshBudget member expiredNow⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (result c p s) ∧ Footprint c p s t ∧ Safe c ∧
    (events c).length ≤ 16 + (1000+1000*(2*c.q.cfg.capacity))*c.q.rows.length := by
  obtain ⟨a,first,h⟩ := beginHeader e
  obtain ⟨t,loop,fin,st,good⟩ := execute e e.valid.rows e.rows (Delta.refl _ _ _) h
  refine ⟨t,⟨a,first,loop⟩,fin,full e st,(safe_initial c).join good.1,?_⟩
  have bd := good.2
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.McShift.RISCV64
