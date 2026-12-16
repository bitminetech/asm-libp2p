import Requirements.ScoreDeliveryARM64Equal
import Proofs.ScoreDeliveryARM64Mesh
import Proofs.ScoreDeliveryARM64Found
import Proofs.ScoreDeliveryARM64Disabled
import Proofs.ScoreDeliveryARM64Empty
import Proofs.ScoreDeliveryARM64Absent
namespace Libp2p.ScoreDelivery.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 38 := by
  simp only [events,visits,route,firstTrace,meshTrace,List.length_append]
  repeat
    first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

theorem finish (e : CallBoundary b s q) : ∃ t, Execution b s t q ∧ Done s t q := by
  by_cases h : active q
  · obtain ⟨hsc,hu,hf⟩ := (outcome q).mp h
    obtain ⟨u,a,ready⟩ := found e hsc hu hf
    obtain ⟨v,d,mid⟩ := toMesh e ready
    obtain ⟨t,c,done⟩ := mesh e h mid
    refine ⟨t,?_,done⟩
    rw [Execution,events,if_pos h]
    exact a.append (d.append c)
  have miss : ∃ u, Segment b s (visits b s q) u ∧ Preserved s u ∧
      ptr u = 0 ∧ u.mem = s.mem := by
    by_cases hsc : enabled q
    · by_cases hu : occupied q
      · exact absent e hsc hu (fun hf => h ((outcome q).mpr ⟨hsc,hu,hf⟩))
      exact empty e hsc hu
    exact disabled e hsc
  obtain ⟨u,step,⟨pc,amb,regs⟩,st,mem⟩ := miss
  refine ⟨u,by simpa [Execution,events,h] using step,pc,?_,?_,st,?_,?_,keep amb regs⟩
  · exact (congrArg State.status amb).trans e.running
  · have eq := congrArg State.sp amb; exact eq
  · simpa [result,reference,h] using mem
  · rw [flags,if_neg h]
    have eq := congrArg State.fpsr amb; exact eq

theorem verified (e : CallBoundary b s q) :
    ∃ t, Execution b s t q ∧ ABI s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  obtain ⟨t,run,pc,live,sp,zero,mem,fp,k⟩ := finish e
  have frame := preserved s q
  refine ⟨t,run,⟨pc,sp,live.trans e.running.symm,k⟩,zero,mem,fp,?_⟩
  rw [Footprint,mem]
  exact ⟨frame.1,frame.2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,visits,firstTrace,meshTrace,a,d]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreDelivery.ARM64
