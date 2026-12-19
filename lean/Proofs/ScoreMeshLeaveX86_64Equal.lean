import Requirements.ScoreMeshLeaveX86_64Equal
import Proofs.ScoreMeshLeaveX86_64Disabled
import Proofs.ScoreMeshLeaveX86_64Empty
import Proofs.ScoreMeshLeaveX86_64Absent
import Proofs.ScoreMeshLeaveX86_64Outside
import Proofs.ScoreMeshLeaveX86_64Young
import Proofs.ScoreMeshLeaveX86_64Met
import Proofs.ScoreMeshLeaveX86_64Penalty
namespace Libp2p.ScoreMeshLeave.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


open BehaviourPenalty.X86_64 (Masked stickyBits)

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 27 := by
  unfold events route
  repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

theorem execute (e : Boundary r b s q) :
    ∃ t, Execution r b s t q ∧ Complete s t q := by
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
  by_cases h5 : Binary64.less .x86_64 q.deliveries q.threshold = true
  case neg => exact met e h0 h1 h2 h3 h4 h5
  exact penalty e h0 h1 h2 h3 h4 h5

theorem verified (e : Boundary r b s q) :
    ∃ t, Execution r b s t q ∧ ABI s t ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  obtain ⟨t,run,abi,status,mem,flags⟩ := execute e
  refine ⟨t,run,abi,status,mem,flags,?_⟩
  rw [Footprint,mem]
  exact frame s q

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d x y sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d,x,y,sp]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreMeshLeave.X86_64
