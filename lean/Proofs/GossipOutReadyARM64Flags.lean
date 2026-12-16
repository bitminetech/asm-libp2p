import Proofs.GossipOutReadyARM64Memory
namespace Libp2p.GossipOutReady.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Entry} {rs : List Entry}
theorem stackOther (e : CallBoundary b s q) {off : Word} (bound : off.toNat+8 ≤ q.size)
    (m : Memory) (j : Nat) (hj : j+8 ≤ 128) (v : Word) :
    peek (poke m (frame s+word j) v) (ptr s+off) = peek m (ptr s+off) := by
  apply freshWord
  intro a ha hf
  apply e.stackApart _ (stackRange hj hf)
  have z : AtByte (ptr s+word off.toNat) 8 a := by simpa [word] using ha
  exact subrange off.toNat bound z

theorem peerUnchanged (e : CallBoundary b s q) :
    peek (poke (spills s) (frame s+word 88) q.peer) (ptr s+q.peer+72) = q.flags := by
  have fit : (q.peer+72).toNat+8 ≤ q.size := by
    have := e.valid.peer.2.2
    bv_omega
  rw [BitVec.add_assoc]
  rw [stackOther e fit _ 88 (by decide)]
  simp only [spills]
  have zero : frame s = frame s+word 0 := (BitVec.add_zero _).symm
  conv => lhs; arg 1; arg 1; arg 1; arg 1; arg 2; rw [zero]
  change peek (poke (poke (poke (poke s.mem (frame s+word 0) (s.readReg64 .x29)) (frame s+word 8) (s.readReg64 .lr)) (frame s+word 16) (ptr s)) (frame s+word 40) (input s)) (ptr s+(q.peer+72)) = q.flags
  rw [stackOther e fit _ 40 (by decide)]
  rw [stackOther e fit _ 16 (by decide)]
  rw [stackOther e fit _ 8 (by decide)]
  rw [stackOther e fit _ 0 (by decide)]
  rw [← BitVec.add_assoc]
  exact e.flags

theorem savedMark (e : CallBoundary b s q) : Saved s q (marked s q) := by
  have z := initialSaved s q
  have d := packed z.stable 88 q.peer (by decide)
  have w := changed d (ptr s+q.peer+72) (q.flags ||| mask q) (fun _ h => Or.inr (Or.inl (h)))
  have keep (j : Nat) (lo : j+8 ≤ 48) :
      peek (marked s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
    have hf : ∀ a, AtByte (frame s+word j) 8 a → ¬AtByte (ptr s+q.peer+72) 8 a :=
      fun _ h g => e.reserved _ (subrange j lo h) (.inl (g))
    exact (freshWord (m:=poke (spills s) (frame s+word 88) q.peer) (q.flags ||| mask q) hf).trans (peek_other (i:=j) (j:=88) s (spills s) q.peer (by omega) (by decide) (by omega))
  exact ⟨w,(keep 0 (by decide)).trans z.fp,
    (keep 8 (by decide)).trans z.lr,
    (keep 16 (by decide)).trans z.state,
    (keep 40 (by decide)).trans z.request⟩

end Libp2p.GossipOutReady.ARM64
