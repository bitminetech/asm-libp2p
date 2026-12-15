import Requirements.PeerTopicARM64Equal
import Proofs.PeerTopicARM64Setup
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.PeerTopic.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  suffices ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧ t.mem = result s q by
    obtain ⟨t,path,abi,st,mem⟩ := this
    refine ⟨t,path,abi,st,mem,?_⟩
    unfold Footprint
    rw [mem]
    have h := stableResult s q
    exact ⟨h.1,h.2.2.2⟩
  by_cases hf : fits q
  · obtain ⟨t,path,inv,mem⟩ := ready e hf
    have st : Stable (owned s q) s.mem t.mem := by rw [mem]; exact startStable hf
    obtain ⟨u,rest,abi,v,res⟩ := body_closed e hf 0 q.n (by omega) inv st
    refine ⟨u,?_,abi,?_,?_⟩
    · unfold Run
      rw [events,if_pos hf]
      exact path.append rest
    · rw [statusEq,if_pos hf]
      exact v
    · rw [res,mem,result,reference,if_pos hf]
  · obtain ⟨u,path,abi,v,res⟩ := short e hf
    refine ⟨u,path,abi,?_,?_⟩
    · rw [statusEq,if_neg hf]
      exact v
    · rw [res,result,reference,if_neg hf]

theorem bodyLength (b : Word) (s : State) (q : Request) (i n : Nat) :
    (body b s q i n).length = 4 + 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [body,List.length_append,ih]
    simp
    omega

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 40 + 6*q.n := by
  unfold events
  split <;> simp [bodyLength] <;> omega

theorem bodySame (b : Word) (q : Request) (i n : Nat)
    (a : (ptr s) = (ptr t)) (d : (arg s) = (arg t))  :
    body b s q i n = body b t q i n := by
  induction n generalizing i with
  | zero => simp [body]
  | succ n ih => simp only [body,a,d,ih]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,bodySame b q 0 q.n a d,a,d,h]⟩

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
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.PeerTopic.ARM64
