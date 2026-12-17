import Proofs.SeenAddARM64Header
namespace Libp2p.SeenAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem rowWrite (e : CallBoundary b s q) (k : Nat) (hk : k+8 ≤ 96) :
    s.mem.canWrite (row (ptr s) q+word k) 8 = true := by
  have := e.valid.rowFit
  simpa only [rowOffset,word,BitVec.ofNat_add,BitVec.add_assoc] using
    (e.stateRights (q.head*96+q.entries+k) (by omega)).2

def keyStartPath : List (Fin 63) := [31, 32, 33, 34, 35, 36, 37, 38]
def keyStartMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (row (ptr s) q) (word q.length)) (row (ptr s) q+8) q.id0) (row (ptr s) q+16) q.id1) (row (ptr s) q+24) q.id2

theorem keyStartPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (keyStartMem s q m) := by
  have h0 := h.record e 0 (by decide) (word q.length)
  have h1 := h0.record e 8 (by decide) q.id0
  have h2 := h1.record e 16 (by decide) q.id1
  have h3 := h2.record e 24 (by decide) q.id2
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h3

def keyEndPath : List (Fin 63) := [39, 40, 41, 42, 43, 44, 45, 46]
def keyEndMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (row (ptr s) q+32) q.id3) (row (ptr s) q+40) q.now) (row (ptr s) q+48) q.status) (row (ptr s) q+64) q.topic

theorem keyEndPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (keyEndMem s q m) := by
  have h4 := h.record e 32 (by decide) q.id3
  have h5 := h4.record e 40 (by decide) q.now
  have h6 := h5.record e 48 (by decide) q.status
  have h7 := h6.record e 64 (by decide) q.topic
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h7

def clearPath : List (Fin 63) := [47, 48, 49, 50]
def clearMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (row (ptr s) q+56) 0) (row (ptr s) q+72) 0) (row (ptr s) q+80) 0) (row (ptr s) q+88) 0

theorem clearPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (clearMem s q m) := by
  have h8 := h.record e 56 (by decide) 0
  have h9 := h8.record e 72 (by decide) 0
  have h10 := h9.record e 80 (by decide) 0
  have h11 := h10.record e 88 (by decide) 0
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h11

theorem filledPlan (e : CallBoundary b s q) : Plan b s q (filled b s q) :=
  clearPlan e (keyEndPlan e (keyStartPlan e (afterOutput e)))

end Libp2p.SeenAdd.ARM64
