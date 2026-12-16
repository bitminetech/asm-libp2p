import Proofs.ScoreRejectedRISCV64Safety
import Proofs.ScoreRejectedRISCV64Again
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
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



structure Final (c : Call) (p : Mapping) (s t m : Machine) (f : Controls) : Prop where
  abi : ABI c p s t
  status : t.regs.get? .x10 = some 0
  memory : t.mem = m.mem
  flagsEq : controls t = f
  saved : Saved c p s t

theorem executeRows (e : Boundary c p s) {xs : List Delivery} {a : Word} {m : Machine} {f : Controls}
    (h : Ready c p s t 9 m) (ptr : t.regs.get? .x12 = some a)
    (count : t.regs.get? .x14 = some (word xs.length)) (fp : controls t = f)
    (bound : xs.length ≤ 13) (subset : xs ⊆ c.q.rows)
    (saved : Saved c p s m) (rows : RowsAt c p s a xs m f) :
    ∃ es u, Loop c p a xs t es u ∧ Final c p s u (finish c p a xs m) (flags raised c.q.cfg xs f) ∧
      Good c a xs es := by
  induction xs generalizing t m a f with
  | nil =>
    obtain ⟨u,run,st,pc,sp,ra,status,mem,ctl⟩ := done e h count saved
    refine ⟨[],u,?_,?_,?_⟩
    · rw [Loop]; exact ⟨rfl,run⟩
    · rw [finish,reference,flags]
      exact ⟨⟨st,pc,sp.trans e.stackPtr.symm,ra⟩,status,mem,ctl.trans fp,Delta.same saved mem⟩
    constructor
    · rw [schedule]; exact safe_epilogue c
    · simp [schedule,epilogue]
    · simp [Traffic]
    simp [Certified]
  | cons x xs ih =>
    rw [RowsAt] at rows
    obtain ⟨halfValue,ok,align,enter,rest⟩ := rows
    obtain ⟨v,first,args⟩ := called e h ptr count bound saved halfValue ok align
    have entry := enter v args.stable args.pc args.link args.sp args.state args.input args.mem (args.fp.trans fp)
    obtain ⟨path,y,run,abi,val,foot,len,bytes⟩ := ScoreInvalid.RISCV64.verified entry
    have member : x ∈ c.q.rows := subset (by simp)
    have delta : Delta p c.stateMem.Contains v y := Delta.widen (P:=(c.inner x).owned) foot (e.counters x member)
    have before : Saved c p s v := Delta.same (prepSaved e saved a x xs) args.mem
    have updated : Saved c p s y := Delta.chain before delta (fun _ h => .inr h)
    have mem := afterMem args val
    obtain ⟨st,ctl⟩ := preservedState args.stable entry run abi val
    have l : Live c p s y 19 := ⟨st,keepImage e (full e updated) (fun _ h => h),abi.2.1⟩
    have ready : Ready c p s y 19 (after c p a x xs m) := ⟨l,abi.2.2.1,mem⟩
    obtain ⟨cursor,left⟩ := resumeData e args delta
    obtain ⟨z,back,next,addr,n,fc⟩ := again (xs:=xs) e ready cursor left
    have ctrl : controls z = raised f (charge c.q.cfg x) := by
      rw [fc,ctl,args.fp,fp]; rfl
    obtain ⟨es,u,loop,fin,good⟩ := ih next addr n ctrl (by simp at bound; omega)
      (fun _ hx => subset (List.mem_cons_of_mem _ hx)) (Delta.same updated mem.symm) rest
    refine ⟨path::es,u,?_,?_,good.cons ok member entry run len bytes⟩
    · rw [Loop]
      exact ⟨v,y,z,path,es,rfl,first,run,back,loop⟩
    rw [finish,reference,flags]
    exact fin

theorem verified (e : Boundary c p s) :
    ∃ es t, Run c p s es t ∧ ABI c p s t ∧ Value c p s t ∧ Footprint c p s t ∧ Safe c ∧
      Traffic c c.q.rows es ∧ Certified c c.q.rows es ∧
      (events c).length + es.flatten.length ≤ 14 + 654*c.q.rows.length := by
  obtain ⟨v,one,h,req,fp⟩ := beginHeader e
  obtain ⟨w,two,hw,ptr,count,fc⟩ := init e h req
  obtain ⟨es,t,loop,fin,g⟩ := executeRows e hw ptr count (fc.trans fp) e.valid.count
    (fun _ h => h) (initialized e) e.rows
  refine ⟨es,t,⟨v,w,one,two,loop⟩,fin.abi,⟨fin.status,fin.memory,fin.flagsEq⟩,full e fin.saved,
    ((safe_initial c).join (safe_initTrace c)).join g.safe,g.traffic,g.valid,?_⟩
  have bound := g.bound
  simp only [events,initial,initTrace,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.ScoreRejected.RISCV64
