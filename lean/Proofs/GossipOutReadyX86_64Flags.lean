import Proofs.GossipOutReadyX86_64Memory
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem stackOther (e : Boundary r b s q) {off : Word} (bound : off.toNat+8 ≤ q.size)
    (m : Mem) (j : Nat) (hj : j+8 ≤ 128) (v : Word) :
    peek (poke m (frame s+word j) v) (s.regs.rdi+off) = peek m (s.regs.rdi+off) := by
  apply freshWord
  intro a ha hf
  apply e.stackApart _ (stackRange hj hf)
  have z : AtByte (s.regs.rdi+word off.toNat) 8 a := by simpa [word] using ha
  exact asRegion.mp (subrange off.toNat bound z)

theorem peerUnchanged (e : Boundary r b s q) :
    peek (poke (spills s) (frame s+word 88) q.peer) (s.regs.rdi+q.peer+72) = q.flags := by
  have fit : (q.peer+72).toNat+8 ≤ q.size := by
    have := e.valid.peer.2.2
    bv_omega
  rw [BitVec.add_assoc]
  rw [stackOther e fit _ 88 (by decide)]
  simp only [spills]
  change peek (poke (poke s.mem (frame s+word 8) s.regs.rdi) (frame s+word 16) s.regs.rsi) (s.regs.rdi+(q.peer+72)) = q.flags
  rw [stackOther e fit _ 16 (by decide)]
  rw [stackOther e fit _ 8 (by decide)]
  rw [← BitVec.add_assoc]
  exact e.flags

theorem savedMark (e : Boundary r b s q) : Saved s q (marked s q) := by
  have z := initialSaved s q
  have d := packed z.stable 88 q.peer (by decide)
  have w := changed d (s.regs.rdi+q.peer+72) (q.flags ||| mask q) (fun _ h => Or.inr (Or.inl (asRegion.mp (h))))
  have keep (j : Nat) (lo : j+8 ≤ 48) :
      peek (marked s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
    have hf : ∀ a, AtByte (frame s+word j) 8 a → ¬AtByte (s.regs.rdi+q.peer+72) 8 a :=
      fun _ h g => e.reserved _ (asRegion.mp (subrange j lo h)) (.inl (asRegion.mp (g)))
    have calcEq := (freshWord (m:=poke (spills s) (frame s+word 88) q.peer) (q.flags ||| mask q) hf).trans (peek_other (i:=j) (j:=88) s (spills s) q.peer (by omega) (by decide) (by omega))
    simpa only [marked,mark,show word 88 = 88 by rfl,poke] using calcEq
  have stable : Stable (owned s q) s.mem (marked s q) := by
    simpa only [marked,mark,show word 88 = 88 by rfl,poke] using w
  exact ⟨stable,(keep 8 (by decide)).trans z.state,
    (keep 16 (by decide)).trans z.request⟩

end Libp2p.GossipOutReady.X86_64
