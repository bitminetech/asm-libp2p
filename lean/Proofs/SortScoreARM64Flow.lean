import Proofs.OnStreamCloseARM64Ready
import Models.SortScoreARM64Trace
import Proofs.SortScoreARM64Data
namespace Libp2p.SortScore.ARM64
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

theorem runPhase {xs : List (Fin 58)} {es : List Observation} {post : State → Prop}
    (h : Located b t xs ∧ trace b t xs = es ∧
      post (roll b t xs)) :
    ∃ u, Segment b t es u ∧ post u := by
  obtain ⟨l,tr,fin⟩ := h
  have run := l.run
  rw [tr] at run
  exact ⟨_,run,fin⟩


def Frame (b : Word) (s t : State) (q : Request) (m : Memory) (p : Word) (i : Nat) :=
  t.pc = b+p ∧ t.status = .Running ∧
  ptr t = ptr s ∧ table t = table s ∧ r64 t .x1 = word q.input.length ∧
  r64 t .x3 = word i ∧ t.mem = m ∧ Kept s t

def Carry (t : State) (q : Request) (j : Nat) (x : Peer) :=
  r64 t .x4 = word j ∧ r64 t .x5 = x.setWidth 64 ∧ r64 t .x6 = key (-1) (q.score x)

def AtPhase (b : Word) (s t : State) (q : Request) (m : Memory) : Phase → Prop
  | .outer i => Frame b s t q m 8 i
  | .inner i j x => Frame b s t q m 100 i ∧ Carry t q j x
  | .place i j x => Frame b s t q m 212 i ∧ Carry t q j x

def AtNew (b : Word) (s t : State) (q : Request) (m : Memory) (i : Nat) (x : Peer) :=
  Frame b s t q m 36 i ∧ r64 t .x5 = x.setWidth 64 ∧ r64 t .x6 = q.score x

def AtOld (b : Word) (s t : State) (q : Request) (m : Memory) (i j : Nat) (x : Peer) (v : Word) :=
  Frame b s t q m 128 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = v ∧ r64 t .x10 = word j

def AtCmp (b : Word) (s t : State) (q : Request) (m : Memory) (i j : Nat) (x : Peer) (v : Word) :=
  Frame b s t q m 188 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = v ∧ r64 t .x10 = word j

end Libp2p.SortScore.ARM64
