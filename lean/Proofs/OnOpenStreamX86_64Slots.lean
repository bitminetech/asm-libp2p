import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64HeapMemory
namespace Libp2p.OnOpenStream.X86_64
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


theorem heapSlot48 (e : Boundary r b s q) (ok : online q) :
    read (allocate b s q) (frame s+64) = conn q := by
  have h1 := stored (looked b s q) (frame s+64) (conn q)
  have h2 := (readDisjoint (a:=frame s) (m:=(write (looked b s q) (frame s+64) (conn q))) 64 56 (by decide) (by decide) (by decide) (4)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4))) 64 80 (by decide) (by decide) (by decide) (word q.count)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)) (frame s+80) (word q.count))) 64 96 (by decide) (by decide) (by decide) (word (bytes q))).trans h3
  exact (heapKeeps e ok 64 (by decide) (by decide)).trans h4

theorem heapSlot40 (e : Boundary r b s q) (ok : online q) :
    read (allocate b s q) (frame s+56) = 4 := by
  have h1 := stored (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)
  have h2 := (readDisjoint (a:=frame s) (m:=(write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4))) 56 80 (by decide) (by decide) (by decide) (word q.count)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)) (frame s+80) (word q.count))) 56 96 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  exact (heapKeeps e ok 56 (by decide) (by decide)).trans h3

theorem heapSlot64 (e : Boundary r b s q) (ok : online q) :
    read (allocate b s q) (frame s+80) = word q.count := by
  have h1 := stored (write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)) (frame s+80) (word q.count)
  have h2 := (readDisjoint (a:=frame s) (m:=(write (write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)) (frame s+80) (word q.count))) 80 96 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  exact (heapKeeps e ok 80 (by decide) (by decide)).trans h2

theorem heapSlot80 (e : Boundary r b s q) (ok : online q) :
    read (allocate b s q) (frame s+96) = word (bytes q) := by
  have h1 := stored (write (write (write (looked b s q) (frame s+64) (conn q)) (frame s+56) (4)) (frame s+80) (word q.count)) (frame s+96) (word (bytes q))
  exact (heapKeeps e ok 96 (by decide) (by decide)).trans h1

theorem payloadSafe (e : Boundary r b s q) (ok : online q) :
    Stable (Rest s q) (spilled s) (write (copyMem b s q) (link s) (b+258)) := by
  have h0 := allocatedSafe e ok
  have h1 := packet h0 (word (bytes q)) 48 (by decide)
  have h2 := packet h1 (word (bytes q)) 72 (by decide)
  have h3 := packet h2 (0) 32 (by decide)
  have h4 := packet h3 (0) 56 (by decide)
  have h5 := packet h4 (0) 64 (by decide)
  exact linkRest h5 (b+258)

theorem copySlot40 (e : Boundary r b s q) (ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+56) = 4 := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 56 (by decide) (b+258)
  have h1 := heapSlot40 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 56 104 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 56 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 56 88 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 56 112 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 56 120 (by decide) (by decide) (by decide) (0)).trans h5
  exact h0.trans h6

theorem copySlot48 (e : Boundary r b s q) (ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+64) = conn q := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 64 (by decide) (b+258)
  have h1 := heapSlot48 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 64 104 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 64 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 64 88 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 64 112 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 64 120 (by decide) (by decide) (by decide) (0)).trans h5
  exact h0.trans h6

theorem copySlot56 (e : Boundary r b s q) (ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+72) = allocation q := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 72 (by decide) (b+258)
  have h1 := allocatedRead e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 72 104 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 72 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 72 88 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 72 112 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 72 120 (by decide) (by decide) (by decide) (0)).trans h5
  exact h0.trans h6

theorem copySlot64 (e : Boundary r b s q) (ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+80) = word q.count := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 80 (by decide) (b+258)
  have h1 := heapSlot64 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 80 104 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 80 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 80 88 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 80 112 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 80 120 (by decide) (by decide) (by decide) (0)).trans h5
  exact h0.trans h6

theorem copySlot72 (e : Boundary r b s q) (_ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+88) = 0 := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 88 (by decide) (b+258)
  have h1 := stored (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)
  have h2 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 88 112 (by decide) (by decide) (by decide) (0)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 88 120 (by decide) (by decide) (by decide) (0)).trans h2
  exact h0.trans h3

theorem copySlot80 (e : Boundary r b s q) (ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+96) = word (bytes q) := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 96 (by decide) (b+258)
  have h1 := heapSlot80 e ok
  have h2 := (readDisjoint (a:=frame s) (m:=(allocate b s q)) 96 104 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 96 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 96 88 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 96 112 (by decide) (by decide) (by decide) (0)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 96 120 (by decide) (by decide) (by decide) (0)).trans h5
  exact h0.trans h6

theorem copySlot88 (e : Boundary r b s q) (_ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+104) = word (bytes q) := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 104 (by decide) (b+258)
  have h1 := stored (allocate b s q) (frame s+104) (word (bytes q))
  have h2 := (readDisjoint (a:=frame s) (m:=(write (allocate b s q) (frame s+104) (word (bytes q)))) 104 128 (by decide) (by decide) (by decide) (word (bytes q))).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 104 88 (by decide) (by decide) (by decide) (0)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 104 112 (by decide) (by decide) (by decide) (0)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 104 120 (by decide) (by decide) (by decide) (0)).trans h4
  exact h0.trans h5

theorem copySlot96 (e : Boundary r b s q) (_ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+112) = 0 := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 112 (by decide) (b+258)
  have h1 := stored (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)
  have h2 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 112 120 (by decide) (by decide) (by decide) (0)).trans h1
  exact h0.trans h2

theorem copySlot104 (e : Boundary r b s q) (_ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+120) = 0 := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 120 (by decide) (b+258)
  have h1 := stored (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0)
  exact h0.trans h1

theorem copySlot112 (e : Boundary r b s q) (_ok : online q) :
    read (write (copyMem b s q) (link s) (b+258)) (frame s+128) = word (bytes q) := by
  have h0 := readLink (m:=(write (write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) e 128 (by decide) (b+258)
  have h1 := stored (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))
  have h2 := (readDisjoint (a:=frame s) (m:=(write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q)))) 128 88 (by decide) (by decide) (by decide) (0)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0))) 128 112 (by decide) (by decide) (by decide) (0)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write (write (write (allocate b s q) (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0))) 128 120 (by decide) (by decide) (by decide) (0)).trans h3
  exact h0.trans h4


end Libp2p.OnOpenStream.X86_64
