import Proofs.GossipPeerUpWords
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Ranges
namespace Libp2p.GossipPeerUp.X86_64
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


theorem keepChain (h : Kept s t) (g : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

theorem linkRest (h : Stable (Rest s q) (saved s q) m) (v : Val) :
    Stable (Rest s q) (saved s q) (write m (link s) v) :=
  wrote h (fun _ g => .inr (.inl g))


theorem packet (st : Stable (Rest s q) (saved s q) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 72) :
    Stable (Rest s q) (saved s q) (write m (frame s+word (64+j)) v) := by
  apply wrote st
  intro x h
  apply Or.inl
  rw [show frame s+word (64+j) = frame s+64+word j by simp [word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  exact sub j hj h

theorem wipeStable (_e : Boundary r b s q) (p : Word) (k : Nat) (st : Stable (Rest s q) (saved s q) m)
    (space : ∀ x, Region p (k*8) x → Region (ptr s) q.extent x) :
    Stable (Rest s q) (saved s q) (Zero.X86_64.storeMany true k m p) := by
  induction k generalizing m p with
  | zero => exact st
  | succ k ih =>
    have one : Stable (Rest s q) (saved s q) (write m p 0) :=
      wrote st (p:=p) (v:=0) (fun x h => .inr (.inr (.inl (space x (by
        have g := sub (n:=8) (w:=(k+1)*8) (p:=p) (a:=x) 0 (by omega)
        exact g (by simpa [word] using h))))))
    exact ih (p+8) one (fun x h => space x (sub 8 (by omega) h))

theorem resetSafe (e : Boundary r b s q) :
    Stable (Rest s q) (saved s q) (write (lookupMem s q) (link s) (b+80)) :=
  linkRest (resetBoth e) (b+80)

def located (b : Word) (s : Cpu) (q : Request) := write (write (lookupMem s q) (link s) (b+80)) (frame s+64) (ring q)
theorem descriptorSafe (e : Boundary r b s q) :
    Stable (Rest s q) (saved s q) (wipeMem b s q) := by
  unfold wipeMem descriptor
  have l := packet (resetSafe e) (ring q) 0 (by decide)
  have d := packet l (word (bytes q)) 8 (by decide)
  have o := packet d 0 16 (by decide)
  exact packet o (word (bytes q)) 24 (by decide)

theorem clearedSafe (e : Boundary r b s q) :
    Stable (Rest s q) (saved s q) (cleared b s q) :=
  wipeStable e _ _ (linkRest (descriptorSafe e) (b+143)) (by rw [alignedSize]; exact e.ringInside)

theorem attemptSafe (e : Boundary r b s q) :
    Stable (Rest s q) (saved s q) (attemptMem b s q) := by
  unfold attemptMem pack
  have p := packet (clearedSafe e) (conn q) 0 (by decide)
  have a := packet p q.stream.target 8 (by decide)
  have c := packet a q.stream.tag 16 (by decide)
  have l := packet c q.stream.list 24 (by decide)
  exact packet l q.stream.count 32 (by decide)

end Libp2p.GossipPeerUp.X86_64
