import Proofs.OnTopicParamsARM64Verify
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem search_unique {xs ys : List TopicGet.Scan.ARM64.Observation}
    (h : TopicGet.Scan.ARM64.ObservedRun b s xs t) (g : TopicGet.Scan.ARM64.ObservedRun b s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next step rest ih =>
    cases g with
    | done => simp at len
    | next step' rest' =>
      cases step with
      | retire i _ f _ =>
        cases step' with
        | retire j _ f' _ =>
          have same := Option.some.inj (f.symm.trans f')
          rw [← same] at rest'
          exact ih rest' (Nat.succ.inj len)

theorem observe_length (s : State) (xs : List Nat) :
    (TopicGet.Scan.ARM64.observePath s xs).length = xs.length := by
  induction xs generalizing s <;> simp_all [TopicGet.Scan.ARM64.observePath]

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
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
    (walk b src p rows).length ≤ 7 * rows.length + 290 := by
  induction rows generalizing p with
  | nil => simp [walk,limitTrace,fullTrace]
  | cons e rows ih =>
    rw [walk]
    have h := ih (p+456)
    split <;> simp [copyLength,limitTrace,probeTrace,advanceTrace,markTrace] <;> omega

theorem bound (e : CallBoundary b s q) :
    (searchEvents b s q).length + (events b s q).length ≤ (10 * q.count + 21) * q.entries.length + 400 := by
  have h := OnTopicParamsSearch.ARM64.call_size q.toRequest
  obtain ⟨_,_,tr⟩ := OnTopicParamsSearch.ARM64.search_execution e.scan
  change TopicGet.Scan.ARM64.observePath s (OnTopicParamsSearch.ARM64.callSites q.toRequest) = searchEvents b s q at tr
  rw [← tr,observe_length]
  have w := walkLength b (arg s) (record (ptr s) q 0) q.entries
  unfold events
  split <;> simp [testTrace,missTrace,updateTrace,copyLength,finishTrace,Nat.add_mul] at * <;> omega

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [searchEvents,a,d],by simp only [events,a,d,h]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome (q:=q) e.scan.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.OnTopicParams.ARM64
