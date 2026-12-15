import Proofs.ScoreInvalidRISCV64Safe
import Proofs.BehaviourPenaltyRISCV64Equal

noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord_mem_congr)

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem verified (e : Boundary c p s) :
    ∃ xs t, Run c p s xs t ∧ ABI c s t ∧ Value c p s t ∧ Footprint c p s t ∧ xs.length ≤ 617 ∧
      BehaviourPenalty.RISCV64.byteTraffic xs =
        if active c.q then BehaviourPenalty.RISCV64.bufferTraffic c.add else [] := by
  by_cases h : active c.q
  case neg =>
    obtain ⟨v,path,st,pc,status,mem⟩ := skip e h
    refine ⟨[],v,⟨v,path,by simp [h]⟩,⟨st.kept,pc,(st.registers .x2 rfl).trans e.stackPtr,
      (st.registers .x1 rfl).trans e.returnPtr⟩,⟨?_,status,?_⟩,?_,by decide,by rw [if_neg h]; rfl⟩
    · simpa [result,reference,h] using mem
    · rw [if_neg h]
      exact ⟨st.registers .fcsr rfl,st.registers .mstatus rfl⟩
    · intro a _
      rw [mem]
  obtain ⟨v,path,r⟩ := ready e h
  have entry := e.add h _ r
  have right : BehaviourPenalty.RISCV64.ReferenceClaim := BehaviourPenalty.RISCV64.equal.reference
  have timing : BehaviourPenalty.RISCV64.TerminationClaim := BehaviourPenalty.RISCV64.equal.termination
  have abi : BehaviourPenalty.RISCV64.ABIClaim := BehaviourPenalty.RISCV64.equal.abi
  have effects : BehaviourPenalty.RISCV64.EffectsClaim := BehaviourPenalty.RISCV64.equal.effects
  have memory : BehaviourPenalty.RISCV64.MemoryClaim := BehaviourPenalty.RISCV64.equal.memorySafety
  obtain ⟨xs,t,run,res,bytes⟩ := right _ _ _ entry
  obtain ⟨_,_,timed,len,_⟩ := timing _ _ _ entry
  obtain ⟨rfl,rfl⟩ := Counter.closed_unique run.retires timed.retires
  obtain ⟨_,_,call,_,_,regs⟩ := abi _ _ _ entry
  obtain ⟨rfl,rfl⟩ := Counter.closed_unique run.retires call.retires
  obtain ⟨_,_,done,tags,io,cycles,choice⟩ := effects _ _ _ entry
  obtain ⟨rfl,rfl⟩ := Counter.closed_unique run.retires done.retires
  obtain ⟨_,_,safeRun,frame,_⟩ := memory _ _ _ entry
  obtain ⟨rfl,rfl⟩ := Counter.closed_unique run.retires safeRun.retires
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
  refine ⟨xs,t,⟨v,path,by rw [if_pos h]; exact run⟩,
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
    exact outside _ ⟨h,i,hi,rfl⟩
  · rw [if_pos h]; exact run.footprint

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t l r
  obtain ⟨xs,u,left,_,⟨_,status,_⟩,_⟩ := verified l
  obtain ⟨ys,v,right,_,⟨_,status',_⟩,_⟩ := verified r
  have same : xs = ys := by
    by_cases h : active c.q
    · obtain ⟨a,seg,ra⟩ := ready l h
      obtain ⟨b,seg',rb⟩ := ready r h
      obtain ⟨x,y⟩ := operands l ra
      obtain ⟨x',y'⟩ := operands r rb
      have trace : BehaviourPenalty.RISCV64.PublicTraceClaim := BehaviourPenalty.RISCV64.equal.publicTrace
      obtain ⟨zs,m,n,h1,h2⟩ := trace _ _ _ _ _ (l.add h _ ra) (r.add h _ rb)
        (x.trans x'.symm) (y.trans y'.symm)
      have first : Run c p s zs m := ⟨a,seg,by rw [if_pos h]; exact h1⟩
      have second : Run c q t zs n := ⟨b,seg',by rw [if_pos h]; exact h2⟩
      exact (unique left first).1.trans (unique second right).1
    · obtain ⟨_,_,a⟩ := left
      obtain ⟨_,_,b⟩ := right
      rw [if_neg h] at a b
      exact a.2.trans b.2.symm
  subst ys
  refine ⟨_,_,_,left,right,?_⟩
  intro _ _ _ _ a b
  obtain ⟨rfl,rfl⟩ := unique left a
  obtain ⟨rfl,rfl⟩ := unique right b
  exact ⟨rfl,status.trans status'.symm⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨xs,t,run,_,_,fp,_,traffic⟩ := verified e
    exact ⟨xs,t,run,fp,safe c,traffic⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨xs,t,run,abi,value,_⟩ := verified e
    exact ⟨xs,t,run,abi,value⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,BehaviourPenalty.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨xs,t,run,abi,value,fp,len,_⟩ := verified e
  · exact ⟨xs,t,run,value,outcome c.q⟩
  · exact ⟨xs,t,run,abi⟩
  · exact ⟨xs,t,run,Nat.add_le_add (bound c) len,abi.2.1,fun _ _ other => unique other run⟩
  · exact ⟨xs,t,run,value,fp⟩

end Libp2p.ScoreInvalid.RISCV64
