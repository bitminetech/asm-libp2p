import Proofs.McPutARM64Header
namespace Libp2p.McPut.ARM64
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

theorem rowWrite (e : CallBoundary b s q) (k : Nat) (hk : k+8 ≤ stride q) :
    s.mem.canWrite (row (ptr s) q+word k) 8 = true := by
  have := e.valid.rowFit
  simpa only [row,word,BitVec.ofNat_add,BitVec.add_assoc] using
    (e.stateRights (position q+k) (by omega)).2

def keyStartPath : List (Fin 60) := [21, 22, 23, 24, 25, 26, 27, 28]
def keyStartMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (row (ptr s) q) (word q.length)) (row (ptr s) q+8) q.id0) (row (ptr s) q+16) q.id1) (row (ptr s) q+24) q.id2

theorem keyStartPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (keyStartMem s q m) := by
  have h0 := h.record e 0 (by unfold stride; omega) (word q.length)
  have h1 := h0.record e 8 (by unfold stride; omega) q.id0
  have h2 := h1.record e 16 (by unfold stride; omega) q.id1
  have h3 := h2.record e 24 (by unfold stride; omega) q.id2
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h3

def keyEndPath : List (Fin 60) := [29, 30, 31, 32, 33, 34, 35, 36]
def keyEndMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (row (ptr s) q+32) q.id3) (row (ptr s) q+40) q.topic) (row (ptr s) q+48) q.payload) (row (ptr s) q+56) q.dataLength

theorem keyEndPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (keyEndMem s q m) := by
  have h4 := h.record e 32 (by unfold stride; omega) q.id3
  have h5 := h4.record e 40 (by unfold stride; omega) q.topic
  have h6 := h5.record e 48 (by unfold stride; omega) q.payload
  have h7 := h6.record e 56 (by unfold stride; omega) q.dataLength
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h7

def stampPath : List (Fin 60) := [37, 38, 39, 40]
def stampMem (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 (m) (row (ptr s) q+64) q.window) (row (ptr s) q+72) 1

theorem stampPlan (e : CallBoundary b s q) (h : Plan b s q m) : Plan b s q (stampMem s q m) := by
  have h8 := h.record e 64 (by unfold stride; omega) q.window
  have h9 := h8.record e 72 (by unfold stride; omega) 1
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using h9

theorem filledPlan (e : CallBoundary b s q) : Plan b s q (filled b s q) :=
  stampPlan e (keyEndPlan e (keyStartPlan e (afterAdd e)))

end Libp2p.McPut.ARM64
