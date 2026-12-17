import Proofs.OnStreamCloseARM64Ready
import Models.CandidatesARM64Trace
import Proofs.CandidatesARM64Data
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def Kept (s t : State) :=
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem runPhase {xs : List (Fin 81)} {es : List Observation} {post : State → Prop}
    (h : Located b t xs ∧ trace b t xs = es ∧
      post (roll b t xs)) :
    ∃ u, Segment b t es u ∧ post u := by
  obtain ⟨l,tr,fin⟩ := h
  have run := l.run
  rw [tr] at run
  exact ⟨_,run,fin⟩


def Frame (b : Word) (s t : State) (q : Request) (m : Memory) (p : Word) (i j : Nat) :=
  t.pc = b+p ∧ t.status = .Running ∧
  ptr t = ptr s ∧ arg t = arg s ∧ peers t = peer (peers s) i ∧ column t = entry (column s) q i ∧
  r64 t .x4 = word i ∧ r64 t .x5 = word j ∧ t.mem = m ∧ Kept s t

end Libp2p.Candidates.ARM64
