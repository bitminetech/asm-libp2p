import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamResetX86_64Bound
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ (found q → ChildSafe (b+400) (seed b s q) q.reset.nodes) := by
  obtain ⟨t,first,live,kept,choice⟩ := setup e
  by_cases h : found q
  · rw [if_pos h] at choice
    obtain ⟨pc,p,ar,sp,m⟩ := choice
    have a : Args b s t q := ⟨pc,p,ar,sp,m,live⟩
    have bd := boundary e h a
    obtain ⟨v,run,abi,_,mem,foot,safe⟩ := StreamReset.X86_64.verified bd
    have st : Stable (owned s q) s.mem v.mem := by
      intro x hx
      refine (foot x (fun z => hx (within e a z).1)).trans ?_
      rw [m];exact stageStable _ _ _ _ (fun z => hx (.inl z))
    have kept' : Kept s v := by
      have g := abi.1
      simp only [Kept,StreamReset.X86_64.Kept] at *
      grind
    have up := abi.2.2.1
    rw [sp,link,BitVec.sub_add_cancel] at up
    obtain ⟨f,last,pres,status,fm,outer⟩ := finish e abi.2.2.2 kept' (abi.2.1.trans (linkValue a)) up st
    refine ⟨f,⟨t,first,?_⟩,pres,status,fm.trans (mem.trans ?_),outer,fun _ => ?_⟩
    · rw [if_pos h]
      exact ⟨v,bd,run,traceEq p ar sp,last⟩
    · have mar : StreamReset.X86_64.marshal (b+400) t = StreamReset.X86_64.marshal (b+400) (seed b s q) := by
        funext m v
        simp only [StreamReset.X86_64.marshal,StreamReset.X86_64.slot,StreamReset.X86_64.frame,sp,seed]
      rw [StreamReset.X86_64.result,mar]
      simp only [result,reference,if_neg ((selected_iff e.valid).mpr h),StreamReset.X86_64.result,
        StreamReset.X86_64.spills,StreamReset.X86_64.initialFrame,StreamReset.X86_64.marshal,
        StreamReset.X86_64.slot,StreamReset.X86_64.frame,m,sp,p,seed,write,StreamReset.X86_64.write]
      rfl
    · simpa only [ChildSafe,StreamReset.X86_64.Safe,StreamReset.X86_64.middle,
        StreamReset.X86_64.slot,StreamReset.X86_64.frame,p,sp,seed] using safe
  rw [if_neg h] at choice
  obtain ⟨pc,sp,m⟩ := choice
  obtain ⟨f,last,pres,status,fm,outer⟩ := finish e live kept pc sp (by rw [m];exact fun _ _ => rfl)
  have z : selected q = 0 := Classical.byContradiction (fun n => h ((selected_iff e.valid).mp n))
  exact ⟨f,⟨t,first,by rw [if_neg h];exact last⟩,pres,status,by rw [fm,m,result,if_pos z],outer,fun g => (h g).elim⟩

end Libp2p.OnStreamReset.X86_64
