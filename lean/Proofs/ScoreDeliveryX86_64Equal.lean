import Requirements.ScoreDeliveryX86_64Equal
import Proofs.ScoreDeliveryX86_64Finish
import Proofs.ScoreDeliveryX86_64Found
import Proofs.ScoreDeliveryX86_64Disabled
import Proofs.ScoreDeliveryX86_64Empty
import Proofs.ScoreDeliveryX86_64Absent
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem bound (b : Val) (s : Cpu) (q : Request) : (events b s q).length ≤ 49 := by
  have start : (visits b s q).length ≤ 21 := by
    unfold visits route
    repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega
  have a : (firstBlock b s q).length ≤ 9 := by
    unfold firstBlock
    split <;> simp
  have d : (meshBlock b s q).length ≤ 9 := by
    unfold meshBlock
    split <;> simp
  unfold events firstTrace meshTrace returnTrace
  repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

theorem verified (e : Boundary r b s q) :
    ∃ t, Execution r b s t q ∧ ABI s t ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  by_cases h : active q
  · obtain ⟨hsc,hu,hf⟩ := (outcome q).mp h
    obtain ⟨v,lookup,ready⟩ := found e hsc hu hf
    obtain ⟨x,d,atMesh⟩ := first e h ready
    obtain ⟨y,f,after⟩ := mesh e h atMesh
    obtain ⟨t,g,abi,st,mem,fp⟩ := exit e h after
    refine ⟨t,?_,abi,st,mem,fp,?_⟩
    · rw [Execution,events,if_pos h]
      simpa only [List.append_assoc] using lookup.append ((d.append f).append g)
    rw [Footprint,mem]
    exact preserved s q
  have miss : ∃ u, Segment r b s (visits b s q) u ∧ Preserved s u ∧
      u.regs.rax = 0 ∧ u.mem = s.mem := by
    by_cases hsc : enabled q
    · by_cases hu : occupied q
      · exact absent e hsc hu (fun hf => h ((outcome q).mpr ⟨hsc,hu,hf⟩))
      exact empty e hsc hu
    exact disabled e hsc
  obtain ⟨u,step,abi,st,mem⟩ := miss
  refine ⟨u,by simpa [Execution,events,h] using step,⟨abi.2.1,abi.2.2.1,abi.2.2.2,savedEq abi.1⟩,st,?_,?_,?_⟩
  · simpa [result,reference,h] using mem
  · rw [FlagsResult,flags,if_neg h]
    exact abi.1.2.2.2.2.2.2.2.2.2.1
  · simp [Footprint,mem]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,visits,firstTrace,firstBlock,meshTrace,meshBlock,returnTrace,a,d,sp]⟩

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
  · exact ⟨t,run,status,mods,fp,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreDelivery.X86_64
