import Proofs.GossipPeerUpWords
import Proofs.GossipPeerUpARM64Ranges
namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem packet (st : Stable (Rest s q) (saved s q) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 64) :
    Stable (Rest s q) (saved s q) (Memory.write64 m (frame s+word (48+j)) v) := by
  apply Stable.word st
  intro x h
  apply Or.inl
  rw [show frame s+word (48+j) = frame s+48+word j by simp [word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  exact subrange j hj h

theorem wipeStable (_e : CallBoundary b s q) (p : Word) (k : Nat) (st : Stable (Rest s q) (saved s q) m)
    (space : ∀ x, Contains p (k*8) x → Contains (ptr s) q.extent x) :
    Stable (Rest s q) (saved s q) (Zero.ARM64.storeMany true k m p) := by
  induction k generalizing m p with
  | zero => exact st
  | succ k ih =>
    have one : Stable (Rest s q) (saved s q) (Memory.write64 m p 0) :=
      st.word (p:=p) (v:=0) (fun x h => .inr (.inl (space x (by
        have g := subrange (n:=8) (cap:=(k+1)*8) (base:=p) (p:=x) 0 (by omega)
        exact g (by simpa [word,HeapFree.word] using h)))))
    exact ih (p+8) one (fun x h => space x (subrange 8 (by omega) h))

theorem resetSafe (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s q) (lookupMem s q) :=
  resetBoth e

def located (_b : Word) (s : State) (q : Request) := Memory.write64 (lookupMem s q) (frame s+48) (ring q)
theorem descriptorSafe (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s q) (wipeMem b s q) := by
  unfold wipeMem descriptor
  have l := packet (resetSafe e) (ring q) 0 (by decide)
  have d := packet l (word (bytes q)) 8 (by decide)
  have o := packet d 0 16 (by decide)
  exact packet o (word (bytes q)) 24 (by decide)

theorem clearedSafe (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s q) (cleared b s q) :=
  wipeStable e _ _ (descriptorSafe e) (by rw [alignedSize]; exact e.ringInside)

theorem attemptSafe (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s q) (attemptMem b s q) := by
  unfold attemptMem pack
  have p := packet (clearedSafe e) (conn q) 0 (by decide)
  have a := packet p q.stream.target 8 (by decide)
  have c := packet a q.stream.tag 16 (by decide)
  have l := packet c q.stream.list 24 (by decide)
  exact packet l q.stream.count 32 (by decide)

end Libp2p.GossipPeerUp.ARM64
