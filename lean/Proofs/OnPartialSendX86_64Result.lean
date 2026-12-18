import Proofs.OnPartialSendX86_64Return
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ Matches b s q t ∧ Footprint s t q

theorem close (e : Boundary r b s q) (d : Live s t (b+264))
    (h : Stable (allBytes s q) s.mem t.mem) (eq : Matches b s q t)
    :
    ∃ v, Chain r b s q t v finish ∧ Done b s v q := by
  obtain ⟨v,part,abi,zero,mem⟩ := restore e d h
  refine ⟨v,⟨v,part,rfl⟩,abi,zero,?_,?_⟩
  · unfold Matches reference at eq ⊢
    cases sel : selection q <;> rw [sel] at eq <;> simpa only [mem] using eq
  · rw [Footprint,mem]
    exact h

theorem unchanged (e : Boundary r b s q) (d : Live s t (b+264))
    (mem : t.mem = m) (st : Stable (SafeStack s) (staged s) m)
    (no : selection q = none) :
    ∃ v, Chain r b s q t v finish ∧ Done b s v q := by
  have same := scratchWrites st
  refine close e d ?_ ?_
  · rw [mem]
    exact weaken same (fun _ h => .inl (.inl h))
  · rw [Matches,reference,no]
    simp only [mem]
    exact same

end Libp2p.OnPartialSend.X86_64
