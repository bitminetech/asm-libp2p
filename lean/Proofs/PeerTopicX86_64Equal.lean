import Requirements.PeerTopicX86_64Equal
import Proofs.PeerTopicX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.PeerTopic.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  suffices ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = status q ∧ t.mem = result s q by
    obtain ⟨t,path,abi,st,mem⟩ := this
    refine ⟨t,path,abi,st,mem,?_⟩
    unfold Footprint
    rw [mem]
    have h := stableResult s q
    exact h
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

theorem bodyLength (b : Word) (s : Cpu) (q : Request) (i n : Nat) :
    (body b s q i n).length = 4 + 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [body,List.length_append,ih]
    simp
    omega

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 40 + 6*q.n := by
  unfold events
  split <;> simp [bodyLength] <;> omega

theorem bodySame (b : Word) (q : Request) (i n : Nat)
    (a : s.regs.rdi = t.regs.rdi) (d : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    body b s q i n = body b t q i n := by
  induction n generalizing i with
  | zero => simp [body,stack]
  | succ n ih => simp only [body,a,d,ih]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d h stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,bodySame b q 0 q.n a d stack,a,d,h,stack]⟩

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
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.PeerTopic.X86_64
