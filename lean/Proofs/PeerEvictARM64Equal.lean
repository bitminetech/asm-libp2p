import Requirements.PeerEvictARM64Equal
import Proofs.PeerEvictARM64Safety
import Proofs.PeerEvictARM64Unique

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem verified {b : Word} {s : State} {q : Request} (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧
      t.mem.read64 (s.readReg64 .x3) = result q ∧ t.mem = expected s q ∧
      Footprint s t q ∧ (events b s q).length ≤ 13*q.count+6*q.row.count+32 := by
  obtain ⟨u,v,pre,inner,resume⟩ := invoke e
  obtain ⟨t,post,regs,status,mem,value,foot⟩ := finish e resume
  exact ⟨t,⟨u,v,pre,inner,resume.pc,post⟩,regs,status,value,mem,foot,bound b s q⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et shape rows peers out stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  have sc (n : Nat) : scan b s q n = scan b t q n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [scan,ih,visit,peers]
  have l : leafTrace b s q = leafTrace b t q := by funext i; simp only [leafTrace,shape,rows,peers]
  simp only [events,before,initial,frame,sc,dispatch,middle,l,afterCall,shape,rows,peers,out,stack]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,frame,_⟩ := verified e
    exact ⟨_,run,frame,safe e⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,PeerRelease.ARM64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,value,mods,_,bound⟩ := verified e
  · exact ⟨t,run,status,value,optimal q 0,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,status,value,mods⟩

end Libp2p.PeerEvict.ARM64
