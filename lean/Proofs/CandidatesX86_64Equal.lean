import Requirements.CandidatesX86_64Equal
import Proofs.CandidatesX86_64Cost
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem result (e : Boundary r b s q) (d : Data s q (reference q) m)
    (hm : t.mem = m.writeSize .q (arg s) (word (reference q).length)) :
    Output s t q ∧ Footprint s t q := by
  have stable := d.full.word (p:=arg s) (v:=(word (reference q).length)) (fun _ h => Or.inr h)
  have foot : Footprint s t q := by
    unfold Footprint
    rw [hm]
    exact stable
  refine ⟨⟨?_,?_,foot⟩,foot⟩
  · rw [hm,readStored]
  intro k x found
  have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose d.length
  rw [hm,← d.contents k x found]
  apply Mem.readN_congr _ _ _ 4
  intro j hj
  apply IdxFind.X86_64.patchOutside
  rintro ⟨l,hl,hit⟩
  exact e.listApart _ _ .count l hl (hit ▸ listByte s lt ⟨j,hj⟩)

theorem execute (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Segment r b s (events b s q) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ Output s t q ∧ Footprint s t q := by
  obtain ⟨v,m,head,h,d⟩ := scan e (Nat.le_refl q.count)
  obtain ⟨u,check,hu⟩ := checkOther e h d (by simp [BitVec.lt_def])
  obtain ⟨t,tail,status,mem,abi⟩ := finishRun e hu d
  have run : Segment r b s (events b s q) t := head.append (check.append tail)
  exact ⟨t,⟨_,run,abi.2.1⟩,run,abi,status,result e d mem⟩

theorem unique (e : Boundary r b s q) (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨_,run,ret⟩ := x
  obtain ⟨_,run',ret'⟩ := y
  exact segment_unique run run' e.externalReturn ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f lists args ps cols stack
  obtain ⟨x,left,one,_⟩ := execute e
  obtain ⟨y,right,two,_⟩ := execute f
  refine ⟨x,y,left,right,one,two,?_⟩
  have same (j k l) : mark b s q j k l = mark b t q j k l := by
    simp only [mark, lists, args, ps, cols, stack]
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
    intro r b s q e
    obtain ⟨t,run,_,_,_,_,foot⟩ := execute e
    exact ⟨t,run,foot⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨t,run,_,abi,_,out,_⟩ := execute e
    exact ⟨t,run,abi,out⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,trace,abi,z,out,_⟩ := execute e
  · exact ⟨t,run,z,out⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,trace,cost b s q⟩
  · exact ⟨t,run,z,out⟩

end Libp2p.Candidates.X86_64
