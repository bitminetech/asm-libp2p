import Proofs.ScoreDeliveryRISCV64Safety
import Proofs.ScoreDeliveryRISCV64Deterministic
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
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



variable {xs ys : Trace} {a old : Word} {on : Prop} [Decidable on]

theorem TraceOf.info (h : TraceOf c p a old on xs) :
    xs.length ≤ 617 ∧ BehaviourPenalty.RISCV64.byteTraffic xs =
      if on then BehaviourPenalty.RISCV64.bufferTraffic (c.child a) else [] := by
  unfold TraceOf at h
  split at h
  · rename_i yes
    obtain ⟨len,_,_,_,run⟩ := h
    exact ⟨len,by rw [if_pos yes]; exact run.footprint⟩
  rename_i no
  rw [h,if_neg no]
  exact ⟨by decide,rfl⟩

theorem TraceOf.same {q : Mapping} (l : TraceOf c p a old on xs) (r : TraceOf c q a old on ys) :
    xs = ys := by
  unfold TraceOf at l r
  by_cases test : on
  · rw [if_pos test] at l r
    obtain ⟨_,_,_,⟨e,x,y⟩,left⟩ := l
    obtain ⟨_,_,_,⟨e',x',y'⟩,right⟩ := r
    have trace : BehaviourPenalty.RISCV64.PublicTraceClaim := BehaviourPenalty.RISCV64.equal.publicTrace
    obtain ⟨zs,m,n,h1,h2⟩ := trace _ _ _ _ _ e e' (x.trans x'.symm) (y.trans y'.symm)
    exact (ScoreInvalid.RISCV64.Counter.closed_unique left.retires h1.retires).1.trans
      (ScoreInvalid.RISCV64.Counter.closed_unique h2.retires right.retires).1
  rw [if_neg test] at l r
  exact l.trans r.symm

theorem verified (e : Boundary c p s) :
    ∃ xs ys t, Run c p s xs ys t ∧ ABI c p s t ∧ Value c p s t ∧
      TraceOf c p c.firstPtr c.q.firstCount (active c.q ∧ c.q.first ≠ 0) xs ∧
      TraceOf c p c.meshPtr c.q.meshCount (active c.q ∧ inMesh c.q) ys := by
  by_cases h : active c.q
  case neg =>
    obtain ⟨u,path,stable,pc,zero,mem,sp,ra,fc⟩ := skip e h
    refine ⟨[],[],u,⟨u,path,by simp [h]⟩,⟨stable,pc,sp,ra⟩,⟨?_,zero,?_⟩,?_,?_⟩
    · intro a _; rw [mem,result,reference,if_neg h]
    · rw [finalFlags,if_neg h]; exact fc
    all_goals simp [TraceOf,h]
  obtain ⟨he,hu,hf⟩ := (outcome c.q).mp h
  obtain ⟨v,steps,ready⟩ := found e he hu hf
  obtain ⟨w,init,pre,reg,topic⟩ := beginScoring e ready
  obtain ⟨xs,x,inc,hx,mid⟩ := first e pre reg topic
  obtain ⟨y,check,next⟩ := member e mid
  obtain ⟨ys,z,inc',hy,done⟩ := mesh e next
  obtain ⟨t,exit,abi,mem,status,fc⟩ := restore e done
  refine ⟨xs,ys,t,⟨v,steps,?_⟩,abi,⟨?_,status,?_⟩,?_,?_⟩
  · rw [if_pos h];exact ⟨w,x,y,z,init,inc,check,inc',exit⟩
  · rw [result,reference,if_pos h]; exact mem
  · rw [finalFlags,if_pos h]; exact fc
  · simpa [TraceOf,h] using hx
  · simpa [TraceOf,h] using hy

theorem footprint (e : Boundary c p s) (v : Value c p s t) : Footprint c p s t := by
  have base : Delta p c.owned s s := Delta.refl _ _ _
  have delta : Delta p c.owned s (result c p s) := by
    unfold result reference
    split
    · have first : Delta p c.owned s (firstStep .riscv64 (storeWord p) c.state c.q s) := by
        unfold firstStep
        split
        · exact base
        have w : c.writable c.firstPtr := .inr (.inl rfl)
        exact Delta.word e base w (wordOwned e w) _
      unfold meshStep
      split
      · have w : c.writable c.meshPtr := .inr (.inr rfl)
        exact Delta.word e first w (wordOwned e w) _
      exact first
    exact base
  exact delta.chain (Q:=c.localMem.Contains) v.1 (fun _ x => .inl x)

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t l r
  obtain ⟨xs,ys,u,left,_,⟨_,status,_⟩,x,y⟩ := verified l
  obtain ⟨xs',ys',v,right,_,⟨_,status',_⟩,x',y'⟩ := verified r
  cases x.same x'
  cases y.same y'
  refine ⟨xs,ys,u,v,left,right,?_⟩
  intro _ _ _ _ _ _ a b
  obtain ⟨rfl,rfl,rfl⟩ := unique left a
  obtain ⟨rfl,rfl,rfl⟩ := unique right b
  exact ⟨rfl,rfl,status.trans status'.symm⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,_,_,run,_,v,x,y⟩ := verified e
    exact ⟨_,_,_,run,footprint e v,safe c,x.info.2,y.info.2⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,_,_,run,abi,v,_⟩ := verified e
    exact ⟨_,_,_,run,abi,v⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,
    BehaviourPenalty.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨xs,ys,t,run,abi,v,x,y⟩ := verified e
  · exact ⟨_,_,_,run,v,outcome c.q⟩
  · exact ⟨_,_,_,run,abi⟩
  · refine ⟨_,_,_,run,?_,abi.2.1,fun _ _ _ g => unique g run⟩
    have a := bound c
    have b := x.info.1
    have d := y.info.1
    omega
  · exact ⟨_,_,_,run,v,footprint e v⟩

end Libp2p.ScoreDelivery.RISCV64
