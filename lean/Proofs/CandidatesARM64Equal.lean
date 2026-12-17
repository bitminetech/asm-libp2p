import Requirements.CandidatesARM64Equal
import Proofs.CandidatesARM64Cost
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem result (e : CallBoundary b s q) (d : Data s q (reference q) m)
    (hm : t.mem = m.write64 (arg s) (word (reference q).length)) :
    Output s t q ∧ Footprint s t q := by
  have stable := d.full.word (p:=arg s) (v:=(word (reference q).length)) (fun _ h => Or.inr h)
  have foot : Footprint s t q := by
    unfold Footprint
    rw [hm]
    exact ⟨stable.1,stable.2.2.2⟩
  refine ⟨⟨?_,?_,foot⟩,foot⟩
  · rw [hm,readWordWrite]
  intro k x found
  have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose d.length
  rw [hm,← d.contents k x found]
  apply PeerEvict.ARM64.agreeRead32
  intro j hj
  apply VarintLength.ARM64.write64_outside
  intro l hit
  exact e.listApart _ _ .count l.val l.isLt (hit ▸ listByte s lt ⟨j,hj⟩)

theorem execute (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Segment b s (events b s q) t ∧ Preserved s t ∧
      peers t = 0 ∧ Output s t q ∧ Footprint s t q := by
  obtain ⟨v,m,head,h,d⟩ := scan e (Nat.le_refl q.count)
  obtain ⟨u,check,hu⟩ := checkOther e h d (by simp [BitVec.lt_def])
  obtain ⟨t,tail,status,mem,abi⟩ := finishRun e hu d
  have run : Segment b s (events b s q) t := head.append (check.append tail)
  exact ⟨t,⟨_,run,abi.1⟩,run,abi,status,result e d mem⟩

theorem unique (e : CallBoundary b s q) (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨_,run,ret⟩ := x
  obtain ⟨_,run',ret'⟩ := y
  exact segment_unique run run' e.returnOutside ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro b s t q e f lists args ps cols
  obtain ⟨x,left,one,_⟩ := execute e
  obtain ⟨y,right,two,_⟩ := execute f
  refine ⟨x,y,left,right,one,two,?_⟩
  have same (j k l) : mark b s q j k l = mark b t q j k l := by
    simp only [mark, lists, args, ps, cols]
  have ph (j k path) : phase b s q j k path = phase b t q j k path := by
    unfold phase
    exact List.map_congr_left (fun l _ => same j k l)
  have ss (j : Nat) : rounds b s q j = rounds b t q j := by
    induction j with
    | zero => exact ph _ _ _
    | succ j ih => simp only [rounds,visit,ih,ph]
  simp only [events,ss,ph]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨t,run,_,_,_,_,foot⟩ := execute e
    exact ⟨t,run,foot⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨t,run,_,abi,_,out,_⟩ := execute e
    exact ⟨t,run,abi,out⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,trace,abi,z,out,_⟩ := execute e
  · exact ⟨t,run,z,out⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,trace,cost b s q⟩
  · exact ⟨t,run,z,out⟩

end Libp2p.Candidates.ARM64
