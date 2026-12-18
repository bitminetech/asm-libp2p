import Proofs.OnOpenStreamARM64HeapMemory
namespace Libp2p.OnOpenStream.ARM64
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


theorem heapSlot48 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (allocate b s q) (frame s+48) = conn q := by
  have h1 := readWordWrite (looked b s q) (frame s+48) (conn q)
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (looked b s q) (frame s+48) (conn q))) 48 40 (by decide) (by decide) (by decide) (4)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4))) 48 64 (by decide) (by decide) (by decide) (word q.count)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)) (frame s+64) (word q.count))) 48 80 (by decide) (by decide) (by decide) (word (bytes q))).trans h3
  exact (heapKeeps e ok 48 (by decide) (by decide)).trans h4

theorem heapSlot40 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (allocate b s q) (frame s+40) = 4 := by
  have h1 := readWordWrite (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4))) 40 64 (by decide) (by decide) (by decide) (word q.count)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)) (frame s+64) (word q.count))) 40 80 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  exact (heapKeeps e ok 40 (by decide) (by decide)).trans h3

theorem heapSlot64 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (allocate b s q) (frame s+64) = word q.count := by
  have h1 := readWordWrite (Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)) (frame s+64) (word q.count)
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)) (frame s+64) (word q.count))) 64 80 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  exact (heapKeeps e ok 64 (by decide) (by decide)).trans h2

theorem heapSlot80 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (allocate b s q) (frame s+80) = word (bytes q) := by
  have h1 := readWordWrite (Memory.write64 (Memory.write64 (Memory.write64 (looked b s q) (frame s+48) (conn q)) (frame s+40) (4)) (frame s+64) (word q.count)) (frame s+80) (word (bytes q))
  exact (heapKeeps e ok 80 (by decide) (by decide)).trans h1

theorem payloadSafe (e : CallBoundary b s q) (ok : online q) :
    Stable (Rest s q) (spilled s) (copyMem b s q) := by
  have h0 := allocatedSafe e ok
  have h1 := packet h0 (word (bytes q)) 48 (by decide)
  have h2 := packet h1 (word (bytes q)) 72 (by decide)
  have h3 := packet h2 (0) 32 (by decide)
  have h4 := packet h3 (0) 56 (by decide)
  have h5 := packet h4 (0) 64 (by decide)
  exact h5

theorem copySlot40 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+40) = 4 := by
  have h1 := heapSlot40 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 40 88 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 40 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 40 72 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 40 96 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 40 104 (by decide) (by decide) (by decide) (0)).trans h5
  exact h6

theorem copySlot48 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+48) = conn q := by
  have h1 := heapSlot48 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 48 88 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 48 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 48 72 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 48 96 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 48 104 (by decide) (by decide) (by decide) (0)).trans h5
  exact h6

theorem copySlot56 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+56) = allocation q := by
  have h1 := allocatedRead e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 56 88 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 56 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 56 72 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 56 96 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 56 104 (by decide) (by decide) (by decide) (0)).trans h5
  exact h6

theorem copySlot64 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+64) = word q.count := by
  have h1 := heapSlot64 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 64 88 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 64 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 64 72 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 64 96 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 64 104 (by decide) (by decide) (by decide) (0)).trans h5
  exact h6

theorem copySlot72 (_e : CallBoundary b s q) (_ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+72) = 0 := by
  have h1 := readWordWrite (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 72 96 (by decide) (by decide) (by decide) (0)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 72 104 (by decide) (by decide) (by decide) (0)).trans h2
  exact h3

theorem copySlot80 (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+80) = word (bytes q) := by
  have h1 := heapSlot80 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 80 88 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 80 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 80 72 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 80 96 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 80 104 (by decide) (by decide) (by decide) (0)).trans h5
  exact h6

theorem copySlot88 (_e : CallBoundary b s q) (_ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+88) = word (bytes q) := by
  have h1 := readWordWrite (allocate b s q) (frame s+88) (word (bytes q))
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (allocate b s q) (frame s+88) (word (bytes q)))) 88 112 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 88 72 (by decide) (by decide) (by decide) (0)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 88 96 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 88 104 (by decide) (by decide) (by decide) (0)).trans h4
  exact h5

theorem copySlot96 (_e : CallBoundary b s q) (_ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+96) = 0 := by
  have h1 := readWordWrite (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0)
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 96 104 (by decide) (by decide) (by decide) (0)).trans h1
  exact h2

theorem copySlot104 (_e : CallBoundary b s q) (_ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+104) = 0 := by
  have h1 := readWordWrite (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0)) (frame s+104) (0)
  exact h1

theorem copySlot112 (_e : CallBoundary b s q) (_ok : online q) :
    Memory.read64 (copyMem b s q) (frame s+112) = word (bytes q) := by
  have h1 := readWordWrite (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))
  have h2 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q)))) 112 72 (by decide) (by decide) (by decide) (0)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0))) 112 96 (by decide) (by decide) (by decide) (0)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0))) 112 104 (by decide) (by decide) (by decide) (0)).trans h3
  exact h4


end Libp2p.OnOpenStream.ARM64
