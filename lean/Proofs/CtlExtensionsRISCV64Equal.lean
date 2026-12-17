import Proofs.ScoreInvalidRISCV64Deterministic
import Proofs.BehaviourPenaltyRISCV64Equal
import Proofs.CtlExtensionsRISCV64Trace
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Execution
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open VarintLength.RISCV64 (patchWord_mem_congr)
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 95}

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (ht : t.regs.get? .PC = some stop) (hu : u.regs.get? .PC = some stop) : t = u := by
  induction h generalizing u ys with
  | done =>
    cases g with
    | done => rfl
    | next _ away => exact False.elim (away ht)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => exact False.elim (beforeReturn hu)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' ht hu





theorem sameLength {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)

theorem unique {rs ss : List Round} {xs ys : Trace}
    (l : Run c p s rs xs t) (r : Run c p s ss ys u) : xs = ys ∧ t = u := by
  obtain ⟨_,v,a,b⟩ := l
  obtain ⟨_,w,d,f⟩ := r
  by_cases h : repeated c.q
  · rw [if_pos h] at b f
    rw [visits,if_pos h] at a d
    have eq := sameLength a d rfl
    subst w
    exact ScoreInvalid.RISCV64.Counter.closed_unique b.retires f.retires
  rw [if_neg h] at b f
  have eq := segment_unique a d b.2.2 f.2.2
  exact ⟨b.2.1.trans f.2.1.symm,b.1.trans (eq.trans f.1.symm)⟩

theorem Stable.kept (h : Stable p s t) : BehaviourPenalty.RISCV64.Kept s t := by
  refine ⟨fun r keep => h.registers r ?_,h.tags,h.effects,h.cycles,h.choices⟩
  cases r <;> first | rfl | contradiction

theorem operands (e : Boundary c p s) (r : Ready c p s t) :
    loadWord p t c.add.counter = c.q.counter ∧ loadWord p t c.add.count = 1 := by
  rw [sameRead p r.2.1]
  exact ⟨e.counter,e.unit⟩

theorem verified {rs : List Round} (sch : Schedule c.q rs) (e : Boundary c p s) :
    ∃ xs t, Run c p s rs xs t ∧ ABI c s t ∧ Value c p s t ∧ Footprint c p s t ∧ xs.length ≤ 617 ∧
      BehaviourPenalty.RISCV64.byteTraffic xs =
        if repeated c.q then BehaviourPenalty.RISCV64.bufferTraffic c.add else [] := by
  by_cases h : repeated c.q
  case neg =>
    obtain ⟨v,_,path,st,pc,status,mem,foot⟩ := executeScan h e sch
    refine ⟨[],v,⟨sch,v,?_,?_⟩,⟨st.kept,pc,(st.registers .x2 rfl).trans e.stackPtr,
      (st.registers .x1 rfl).trans e.returnPtr⟩,⟨mem,status,?_⟩,foot,by decide,by rw [if_neg h]; rfl⟩
    · rw [visits,if_neg h]; exact path
    · rw [if_neg h]; exact ⟨rfl,rfl,pc⟩
    · rw [if_neg h]
      exact ⟨st.registers .fcsr rfl,st.registers .mstatus rfl⟩
  obtain ⟨v,path,r⟩ := penalty e h
  have entry := e.add h _ r
  have right : BehaviourPenalty.RISCV64.ReferenceClaim := BehaviourPenalty.RISCV64.equal.reference
  have timing : BehaviourPenalty.RISCV64.TerminationClaim := BehaviourPenalty.RISCV64.equal.termination
  have abi : BehaviourPenalty.RISCV64.ABIClaim := BehaviourPenalty.RISCV64.equal.abi
  have effects : BehaviourPenalty.RISCV64.EffectsClaim := BehaviourPenalty.RISCV64.equal.effects
  have memory : BehaviourPenalty.RISCV64.MemoryClaim := BehaviourPenalty.RISCV64.equal.memorySafety
  obtain ⟨xs,t,run,res,bytes⟩ := right _ _ _ entry
  obtain ⟨_,_,timed,len,_⟩ := timing _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires timed.retires
  obtain ⟨_,_,call,_,_,regs⟩ := abi _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires call.retires
  obtain ⟨_,_,done,tags,io,cycles,choice⟩ := effects _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires done.retires
  obtain ⟨_,_,safeRun,frame,_⟩ := memory _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires safeRun.retires
  have initial := r.1.kept
  have kept : BehaviourPenalty.RISCV64.Kept s t :=
    ⟨fun a ok => (regs a ok).trans (initial.registers a ok),tags.trans initial.tags,
     io.trans initial.effects,cycles.trans initial.cycles,choice.trans initial.choices⟩
  obtain ⟨x,y⟩ := operands e r
  have ref : BehaviourPenalty.RISCV64.reference c.add p v = increment .riscv64 c.q := by
    unfold BehaviourPenalty.RISCV64.reference increment
    unfold loadWord at x y
    rw [x,y]
  rw [ref] at res bytes
  have mem := res.memory.trans (patchWord_mem_congr v s _ _ r.2.1)
  refine ⟨xs,t,⟨sch,v,by rw [visits,if_pos h]; exact path,by rw [if_pos h]; exact run⟩,
    ⟨kept,res.returned,(kept.registers .x2 rfl).trans e.stackPtr,
     (kept.registers .x1 rfl).trans e.returnPtr⟩,⟨?_,res.status,?_⟩,?_,len,?_⟩
  · rw [result,reference,if_pos h]
    exact mem
  · rw [if_pos h]
    obtain ⟨ctl,status,fc,ms,endF,endM⟩ := res.floating
    exact ⟨⟨mem,res.returned,res.status,ctl,status,
      (r.1.registers .fcsr rfl).symm.trans fc,(r.1.registers .mstatus rfl).symm.trans ms,endF,endM⟩,bytes⟩
  · intro a outside
    rw [frame a,r.2.1]
    intro i hi
    rw [← entry.writableContiguous i hi]
    apply outside
    have inside := region_contains_offset _ e.actionValid (32 + i) (by unfold Call.actionMem; simp; omega)
    simpa [Call.owned,BehaviourPenalty.RISCV64.addressAt,Call.add,Call.actionMem,address,word,BitVec.ofNat_add,BitVec.add_assoc] using inside
  · rw [if_pos h]; exact run.footprint

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t l r
  obtain ⟨rs,sch⟩ := schedule l.valid
  obtain ⟨xs,u,left,_,⟨_,status,_⟩,_⟩ := verified sch l
  obtain ⟨ys,v,right,_,⟨_,status',_⟩,_⟩ := verified sch r
  have same : xs = ys := by
    by_cases h : repeated c.q
    · obtain ⟨a,seg,ra⟩ := penalty l h
      obtain ⟨b,seg',rb⟩ := penalty r h
      obtain ⟨x,y⟩ := operands l ra
      obtain ⟨x',y'⟩ := operands r rb
      have trace : BehaviourPenalty.RISCV64.PublicTraceClaim := BehaviourPenalty.RISCV64.equal.publicTrace
      obtain ⟨zs,m,n,h1,h2⟩ := trace _ _ _ _ _ (l.add h _ ra) (r.add h _ rb)
        (x.trans x'.symm) (y.trans y'.symm)
      have first : Run c p s rs zs m := ⟨sch,a,by rw [visits,if_pos h]; exact seg,by rw [if_pos h]; exact h1⟩
      have second : Run c q t rs zs n := ⟨sch,b,by rw [visits,if_pos h]; exact seg',by rw [if_pos h]; exact h2⟩
      exact (unique left first).1.trans (unique second right).1
    · obtain ⟨_,_,_,a⟩ := left
      obtain ⟨_,_,_,b⟩ := right
      rw [if_neg h] at a b
      exact a.2.1.trans b.2.1.symm
  subst ys
  exact ⟨rs,xs,u,v,left,right,status.trans status'.symm⟩

theorem allowed {rs : List Round} (e : Boundary c p s) (sch : Schedule c.q rs) :
    Permitted c (visits c rs) := by
  unfold visits
  split
  · simp [Permitted,penaltyPath,event,Call.allowed,Call.readable,Call.field]
  exact safe e.valid sch

theorem limit {rs : List Round} (sch : Schedule c.q rs) :
    (visits c rs).length ≤ 24 + 580 * (c.q.input.length+1) := by
  unfold visits
  split
  · simp [penaltyPath]; omega
  exact cost sch

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨rs,sch⟩ := schedule e.valid
    obtain ⟨xs,t,run,_,_,fp,_,traffic⟩ := verified sch e
    exact ⟨rs,xs,t,run,fp,allowed e sch,traffic⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨rs,sch⟩ := schedule e.valid
    obtain ⟨xs,t,run,abi,value,_⟩ := verified sch e
    exact ⟨rs,xs,t,run,abi,value⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,BehaviourPenalty.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨rs,sch⟩ := schedule e.valid
    obtain ⟨xs,t,run,abi,value,fp,len,_⟩ := verified sch e
  · exact ⟨rs,xs,t,run,value⟩
  · exact ⟨rs,xs,t,run,abi⟩
  · exact ⟨rs,xs,t,run,by have := limit sch;omega,abi.2.1,fun _ _ _ other => unique other run⟩
  · exact ⟨rs,xs,t,run,value,fp⟩

end Libp2p.CtlExtensions.RISCV64
