import Proofs.OnTopicParamsX86_64Verify
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem search_unique {stop : Val} {xs ys : List Observation}
    (h : TopicGet.Scan.X86_64.Segment r b stop s xs t) (g : TopicGet.Scan.X86_64.Segment r b stop s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next i _ _ f _ _ rest ih =>
    cases g with
    | done => simp at len
    | next j _ _ f' _ _ rest' =>
      have same := Option.some.inj (f.symm.trans f')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,h₁,h₂⟩ := h
  obtain ⟨y,g₁,g₂⟩ := g
  have same := search_unique h₁ g₁ rfl
  subst y
  exact segment_unique h₂ g₂ rfl

theorem copyLength (b src p : Word) (j n : Nat) : (copies b src p j n).length = 5*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.length_append,ih]
    simp [copyTrace]
    omega

theorem walkLength (b src p : Word) (rows : List Entry) :
    (walk b src p rows).length ≤ 8 * rows.length + 290 := by
  induction rows generalizing p with
  | nil => simp [walk,limitTrace,fullTrace]
  | cons e rows ih =>
    rw [walk]
    have h := ih (p+456)
    split <;> simp [copyLength,limitTrace,probeTrace,advanceTrace,markTrace] <;> omega

theorem bound (e : Boundary r b s q) :
    (searchEvents b s q).length + (events b s q).length ≤ (8 * q.count + 21) * q.entries.length + 400 := by
  have h := OnTopicParamsSearch.X86_64.call_size q.toRequest
  obtain ⟨_,_,tr⟩ := OnTopicParamsSearch.X86_64.search_execution e.scan
  change TopicGet.Scan.X86_64.eventPath s (OnTopicParamsSearch.X86_64.callSites q.toRequest) = searchEvents b s q at tr
  rw [← tr,TopicGet.Scan.X86_64.eventPath_length]
  have w := walkLength b s.regs.rsi (record s.regs.rdi q 0) q.entries
  unfold events
  split <;> simp [testTrace,missTrace,updateTrace,copyLength,finishTrace,Nat.add_mul] at * <;> omega

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d h stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [searchEvents,a,d],by simp only [events,a,d,h,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome (q:=q) e.scan.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.OnTopicParams.X86_64
