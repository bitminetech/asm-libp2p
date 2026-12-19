import Requirements.ScoreMeshLeaveARM64Equal
import Proofs.ScoreMeshLeaveARM64Disabled
import Proofs.ScoreMeshLeaveARM64Empty
import Proofs.ScoreMeshLeaveARM64Absent
import Proofs.ScoreMeshLeaveARM64Outside
import Proofs.ScoreMeshLeaveARM64Young
import Proofs.ScoreMeshLeaveARM64Met
import Proofs.ScoreMeshLeaveARM64Penalty
namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 25 := by
  unfold events route
  repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

theorem execute (e : CallBoundary b s q) :
    ∃ t, Execution b s t q ∧ Complete s t q := by
  by_cases h0 : enabled q
  case neg => exact disabled e h0
  by_cases h1 : occupied q
  case neg => exact empty e h0 h1
  by_cases h2 : configured q
  case neg => exact absent e h0 h1 h2
  by_cases h3 : joined q
  case neg => exact outside e h0 h1 h2 h3
  by_cases h4 : mature q
  case neg => exact young e h0 h1 h2 h3 h4
  by_cases h5 : Binary64.less .arm64 q.deliveries q.threshold = true
  case neg => exact met e h0 h1 h2 h3 h4 h5
  exact penalty e h0 h1 h2 h3 h4 h5

theorem verified (e : CallBoundary b s q) :
    ∃ t, Execution b s t q ∧ ABI s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  obtain ⟨t,run,abi,status,mem,flags⟩ := execute e
  refine ⟨t,run,abi,status,mem,flags,?_⟩
  rw [Footprint,mem]
  exact ⟨(frame s q).1,(frame s q).2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d x y
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d,x,y]⟩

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
  · exact ⟨t,run,status,mods,fp⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreMeshLeave.ARM64
