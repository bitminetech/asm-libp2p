import Proofs.OnConnectedARM64Tail
import Proofs.OnConnectedARM64Full
import Proofs.OnConnectedARM64Prefix
import Proofs.OnConnectedARM64Stale
import Proofs.OnConnectedARM64Quic
import Proofs.OnConnectedARM64Outside
import Requirements.OnConnectedARM64Equal
namespace Libp2p.OnConnected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases hi : inTable q
  case neg =>
    obtain ⟨u,run,abi,code,mem⟩ := outside e hi
    refine ⟨u,?_,abi,?_,?_,?_⟩
    · simpa [Run,events,commit,hit,e,hi] using run
    · simpa [status,hit,e,hi] using code
    · simpa [result,reference,commit,hit,e,hi] using mem
    · unfold Footprint
      rw [mem]
      exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  by_cases hd : dialing q
  case neg =>
    obtain ⟨u,run,abi,code,mem⟩ := stale e hi hd
    refine ⟨u,?_,abi,?_,?_,?_⟩
    · simpa [Run,events,commit,hit,e,hi,hd] using run
    · simpa [status,hit,e,hi,hd] using code
    · simpa [result,reference,commit,hit,e,hi,hd] using mem
    · unfold Footprint
      rw [mem]
      exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  by_cases ht : tcp q
  case neg =>
    obtain ⟨u,run,abi,code,mem⟩ := quic e hi hd ht
    refine ⟨u,?_,abi,?_,?_,?_⟩
    · simpa [Run,events,commit,hit,hi,hd,ht] using run
    · simpa [status,hit,hi,hd,ht] using code
    · simpa [result,reference,commit,hit,hi,hd,ht] using mem
    · unfold Footprint
      rw [mem]
      exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  by_cases hf : fits q
  case neg =>
    obtain ⟨u,run,abi,code,mem⟩ := full e hi hd ht hf
    refine ⟨u,?_,abi,?_,?_,?_⟩
    · simpa [Run,events,commit,hit,hi,hd,ht,hf] using run
    · simpa [status,hit,hi,hd,ht,hf] using code
    · simpa [result,reference,commit,hit,hi,hd,ht,hf] using mem
    · unfold Footprint
      rw [mem]
      exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  have all : commit q := ⟨⟨hi,hd,ht⟩,hf⟩
  obtain ⟨v,first,cur,mem⟩ := reserve e hi hd ht hf
  have st : Stable (owned s q) s.mem v.mem := by rw [mem]; exact bookedStable s q all
  obtain ⟨u,rest,abi,zero,eq,last⟩ := copy e all 0 28 rfl cur st
  rw [mem] at eq
  refine ⟨u,?_,abi,by simpa [status,hf] using zero,?_,⟨last.1,last.2.2.2⟩⟩
  · rw [Run,events,if_pos all]
    exact first.append rest
  · simp only [result,reference,if_pos all,length]
    exact eq

theorem copyLength (b p d : Word) (i n : Nat) : (copying b p d i n).length = 6*n + 2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copying,ih]; omega

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 230 := by
  by_cases i : inTable q <;> by_cases d : dialing q <;>
    by_cases t : tcp q <;> by_cases f : fits q <;>
    simp [events,start,finish,commit,hit,i,d,t,f,copyLength]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,start,finish,a,d,h]⟩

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

end Libp2p.OnConnected.ARM64
