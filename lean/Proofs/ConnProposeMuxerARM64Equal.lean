import Proofs.ConnProposeMuxerARM64Tail
import Proofs.ConnProposeMuxerARM64Full
import Proofs.ConnProposeMuxerARM64Prefix01
import Proofs.ConnProposeMuxerARM64Prefix10
import Proofs.ConnProposeMuxerARM64Prefix11
import Requirements.ConnProposeMuxerARM64Equal
namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem init (e : CallBoundary b s q) (hf : fits q) :
    ∃ u, Segment b s (start b s q) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  by_cases y : yamux q
  · by_cases m : mplex q
    · exact prefix11 e hf y m
    · exact prefix10 e hf y m
  exact prefix01 e hf y ((outcome q).2.2.2.mpr (.inl y))

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases hf : fits q
  · obtain ⟨v,first,cur,mem⟩ := init e hf
    have st : Stable (owned s q) s.mem v.mem := by rw [mem]; exact bookedStable s q
    obtain ⟨u,rest,abi,zero,eq,last⟩ := copy e hf 0 34 rfl cur st
    rw [mem] at eq
    refine ⟨u,?_,abi,by rw [status,if_pos hf]; exact zero,?_,⟨last.1,last.2.2.2⟩⟩
    · rw [Run,events,if_pos hf]
      exact first.append rest
    · rw [result,reference,if_pos hf,length]
      exact eq
  obtain ⟨u,run,abi,one,mem⟩ := full e hf
  refine ⟨u,?_,abi,by rw [status,if_neg hf]; exact one,?_,?_⟩
  · rw [Run,events,if_neg hf,List.append_nil]
    exact run
  · rw [result,reference,if_neg hf]
    exact mem
  · unfold Footprint
    rw [mem]
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem copyLength (b p d : Word) (i n : Nat) : (copying b p d i n).length = 6*n + 2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copying,ih]; omega

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 230 := by
  by_cases f : fits q <;> by_cases y : yamux q <;> by_cases m : mplex q <;>
    simp [events,start,finish,f,y,m,copyLength]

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




end Libp2p.ConnProposeMuxer.ARM64
