import Proofs.ScoreValidRISCV64Safety
import Proofs.ScoreValidRISCV64Again
noncomputable section
namespace Libp2p.ScoreValid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



structure Final (c : Call) (p : Mapping) (s t m : Machine) (f : Controls) : Prop where
  abi : ABI c p s t
  status : t.regs.get? .x10 = some 0
  memory : SameOutside c p m t
  flagsEq : controls t = f
  saved : Saved c p s t

theorem executeRows (e : Boundary c p s) {xs : List Delivery} {a : Word} {m n : Machine} {f : Controls}
    (h : Ready c p s t 9 m) (ptr : t.regs.get? .x12 = some a)
    (count : t.regs.get? .x14 = some (word xs.length)) (fp : controls t = f)
    (bound : xs.length ≤ 13) (subset : xs ⊆ c.q.rows)
    (saved : Saved c p s m) (prior : SameOutside c p n m) (rows : RowsAt c p s a xs n f) :
    ∃ es u, Loop c p a xs t es u ∧ Final c p s u (finish c p a xs n) (flags raised c.q.cfg xs f) ∧
      Good c a xs es := by
  induction xs generalizing t m n a f with
  | nil =>
    obtain ⟨u,run,st,pc,sp,ra,status,mem,ctl⟩ := done e h count saved
    refine ⟨[],u,?_,?_,?_⟩
    · rw [Loop]; exact ⟨rfl,run⟩
    · rw [finish,reference,flags]
      exact ⟨⟨st,pc,sp.trans e.stackPtr.symm,ra⟩,status,(fun i hi => by rw [mem];exact prior i hi),ctl.trans fp,Delta.same saved mem⟩
    constructor
    · rw [schedule]; exact safe_epilogue c
    · simp [schedule,epilogue]
    · simp [Traffic]
    simp [Certified]
  | cons x xs ih =>
    rw [RowsAt] at rows
    obtain ⟨layout,rest⟩ := rows
    obtain ⟨halfValue,ok,align,enter⟩ := layout m prior
    obtain ⟨v,first,args⟩ := called e h ptr count bound saved halfValue ok align
    have entry := enter v args.stable args.pc args.link args.sp args.state args.input args.mem (args.fp.trans fp)
    obtain ⟨left,right,y,run,abi,val,ls,rs⟩ := ScoreDelivery.RISCV64.verified entry
    have foot := ScoreDelivery.RISCV64.footprint entry val
    have member : x ∈ c.q.rows := subset (by simp)
    have delta : Delta p c.updates v y := Delta.widen (P:=(c.inner x).owned) foot (e.counters x member)
    have before : Saved c p s v := Delta.same (prepSaved e saved a x xs) args.mem
    have updated : Saved c p s y := Delta.chain before delta (fun _ h => .inr h)
    have mem := afterMem prior args val
    obtain ⟨st,ctl⟩ := preservedState args.stable abi val
    have l : Live c p s y 19 := ⟨st,keepImage e (full e updated) (fun _ h => h),abi.2.1⟩
    have ready : Ready c p s y 19 y := ⟨l,abi.2.2.1,rfl⟩
    obtain ⟨cursor,remaining⟩ := resumeData e args delta
    obtain ⟨z,back,next,addr,n,fc⟩ := again (xs:=xs) e ready cursor remaining
    have ctrl : controls z = raised f (charge c.q.cfg x) := by
      rw [fc,ctl,args.fp,fp]; rfl
    have cleared : Saved c p s (storeWord p y (c.frame+56) 0) := by
      have w : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
      exact Delta.word e updated w (part (k:=32) (by decide) (by simp [word,BitVec.add_assoc])) 0
    obtain ⟨es,u,loop,fin,good⟩ := ih next addr n ctrl (by simp at bound; omega)
      (fun _ hx => subset (List.mem_cons_of_mem _ hx)) cleared (sameWrite x mem (c.frame+56) 0) rest
    refine ⟨left::right::es,u,?_,?_,good.cons ok member entry run ls.info.1 rs.info.1 ⟨ls.info.2,rs.info.2⟩⟩
    · rw [Loop]
      exact ⟨v,y,z,left,right,es,rfl,first,run,back,loop⟩
    rw [finish,reference,flags]
    have offset : c.input + 16 = c.frame+56 := by simp [Call.input,BitVec.add_assoc]
    rw [offset]
    exact fin

theorem verified (e : Boundary c p s) :
    ∃ es t, Run c p s es t ∧ ABI c p s t ∧ Value c p s t ∧ Footprint c p s t ∧ Safe c ∧
      Traffic c c.q.rows es ∧ Certified c c.q.rows es ∧
      (events c).length + es.flatten.length ≤ 14 + 1342*c.q.rows.length := by
  obtain ⟨v,one,h,req,fp⟩ := beginHeader e
  obtain ⟨w,two,hw,ptr,count,fc⟩ := init e h req
  obtain ⟨es,t,loop,fin,g⟩ := executeRows e hw ptr count (fc.trans fp) e.valid.count
    (fun _ h => h) (initialized e) (fun _ _ => rfl) e.rows
  refine ⟨es,t,⟨v,w,one,two,loop⟩,fin.abi,⟨fin.status,fin.memory,fin.flagsEq⟩,full e fin.saved,
    ((safe_initial c).join (safe_initTrace c)).join g.safe,g.traffic,g.valid,?_⟩
  have bound := g.bound
  simp only [events,initial,initTrace,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.ScoreValid.RISCV64
