import Proofs.OnOpenStreamX86_64Allocate
import Proofs.OnOpenStreamX86_64Open
import Proofs.OnOpenStreamX86_64Failure
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Search
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem verifyStream (e : Boundary r b s q) (sel : selected q) (d : Live s t (b+191))
    (mem : t.mem = allocate b s q) (dst : out t = allocation q) :
    ∃ z, Chain r b s q t z (streamRoute q) ∧ Done b s z q ∧ Correct q := by
  obtain ⟨u,w,pre,copy,d1,cm,change⟩ := copyCall e sel d mem dst
  obtain ⟨x,y,v,sub,attempted,inspect,d2,mv,st,why,ok⟩ := openCall e sel d1 rfl cm change
  obtain ⟨⟨nz,active⟩,list⟩ := sel
  have good := correct e.valid (fun _ => ok)
  unfold streamRoute
  by_cases no : opened q = 0
  · rw [if_pos no] at d2 ⊢
    have bad : failed q := by simp only [failed,outcome,if_neg nz,if_neg (fun (h : phase q ≠ 6) => h active),if_neg list,if_pos no]; decide
    have pend : Pending b s q (attempt b s w.mem q.stream) := by
      simp only [Pending,if_neg nz,if_neg (fun (h : phase q ≠ 6) => h active),if_neg list]
      exact ⟨w.mem,cm,rfl⟩
    obtain ⟨z,tail,abi,status,final,foot⟩ := failCall e d2 mv st bad pend 4 why
    refine ⟨z,⟨u,pre,w,copy,x,sub,y,attempted,v,inspect,tail⟩,
      ⟨abi,status,⟨w.mem,fun _ => cm,?_⟩,foot⟩,good⟩
    simp only [result,reference,if_neg nz,if_neg (fun (h : phase q ≠ 6) => h active),if_neg list,if_pos no]
    exact final
  · rw [if_neg no] at d2 ⊢
    obtain ⟨z,f,abi,status,final,foot⟩ := finish e d2 mv st
    refine ⟨z,⟨u,pre,w,copy,x,sub,y,attempted,v,inspect,z,f,rfl⟩,
      ⟨abi,status,⟨w.mem,fun _ => cm,?_⟩,foot⟩,good⟩
    simp only [result,reference,if_neg nz,if_neg (fun (h : phase q ≠ 6) => h active),if_neg list,if_neg no]
    exact final

theorem verifyHeap (e : Boundary r b s q) (ok : online q) (d : Live s t (b+120))
    (mem : t.mem = connected b s q) (input : ptr t = ptr s) :
    ∃ z, Chain r b s q t z (heapRoute q) ∧ Done b s z q ∧ Correct q := by
  obtain ⟨u,w,v,pre,alloc,check,d1,mv,dst⟩ := allocateCall e ok d mem input
  unfold heapRoute
  by_cases no : allocation q = 0
  · rw [if_pos no] at d1 ⊢
    have empty : ¬selected q := fun h => h.2 no
    have bad : failed q := by simp only [failed,outcome,if_neg ok.1,if_neg (fun (h : phase q ≠ 6) => h ok.2),if_pos no]; decide
    have pend : Pending b s q (allocate b s q) := by simp only [Pending,if_neg ok.1,if_neg (fun (h : phase q ≠ 6) => h ok.2),if_pos no]
    obtain ⟨z,tail,abi,status,final,foot⟩ := failCall e d1 mv (allocatedSafe e ok) bad pend 4 (heapSlot40 e ok)
    refine ⟨z,⟨u,pre,w,alloc,v,check,tail⟩,⟨abi,status,⟨s.mem,fun h => (empty h).elim,?_⟩,foot⟩,
      correct e.valid (fun h => (empty h).elim)⟩
    simp only [result,reference,if_neg ok.1,if_neg (fun (h : phase q ≠ 6) => h ok.2),if_pos no]
    exact final
  · rw [if_neg no] at d1 ⊢
    obtain ⟨z,tail,done,good⟩ := verifyStream e ⟨ok,no⟩ d1 mv dst
    exact ⟨z,⟨u,pre,w,alloc,v,check,tail⟩,done,good⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨u,w,t,pre,call,check,d,mem,p⟩ := search e
  unfold Run route
  by_cases missing : peer q = 0
  · rw [if_pos missing] at d ⊢
    have empty : ¬selected q := fun h => h.1.1 missing
    have bad : failed q := by simp only [failed,outcome,if_pos missing]; decide
    have pend : Pending b s q (looked b s q) := by simp only [Pending,if_pos missing]
    obtain ⟨z,tail,abi,status,final,foot⟩ := failCall e d mem (lookedSafe b s q) bad pend 6 (initialReason e)
    refine ⟨z,⟨u,pre,w,call,t,check,tail⟩,⟨abi,status,⟨s.mem,fun h => (empty h).elim,?_⟩,foot⟩,
      correct e.valid (fun h => (empty h).elim)⟩
    simp only [result,reference,if_pos missing]
    exact final
  · rw [if_neg missing] at d ⊢
    obtain ⟨owner,base,header⟩ := beforeAlloc e missing
    obtain ⟨v,inspect,d1,mv,p0⟩ := stepInspect e d mem (lookedSafe b s q) missing owner base header p
    by_cases active : phase q = 6
    · rw [if_pos active] at d1
      rw [if_neg (fun (h : phase q ≠ 6) => h active)]
      obtain ⟨z,tail,done,good⟩ := verifyHeap e ⟨missing,active⟩ d1 mv p0
      exact ⟨z,⟨u,pre,w,call,t,check,v,inspect,tail⟩,done,good⟩
    · rw [if_neg active] at d1
      rw [if_pos active]
      have empty : ¬selected q := fun h => active h.1.2
      have bad : failed q := by simp only [failed,outcome,if_neg missing,if_pos active]; decide
      have pend : Pending b s q (connected b s q) := by simp only [Pending,if_neg missing,if_pos active]
      have reason := (readLater (a:=frame s) (m:=looked b s q) 56 64
        (by decide) (by decide) (conn q)).trans (initialReason e)
      have mc : v.mem = connected b s q := mv
      obtain ⟨z,tail,abi,status,final,foot⟩ := failCall e d1 mc (connectedSafe b s q) bad pend 6 reason
      refine ⟨z,⟨u,pre,w,call,t,check,v,inspect,tail⟩,⟨abi,status,⟨s.mem,fun h => (empty h).elim,?_⟩,foot⟩,
        correct e.valid (fun h => (empty h).elim)⟩
      simp only [result,reference,if_neg missing,if_pos active]
      exact final

end Libp2p.OnOpenStream.X86_64
