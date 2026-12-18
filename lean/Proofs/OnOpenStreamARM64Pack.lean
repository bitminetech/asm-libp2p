import Proofs.OnOpenStreamARM64Slots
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

theorem packSafe (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (pack s q.stream m) := by
  have c := packet st (StreamOpen.conn q.stream) 32 (by decide)
  have a := packet c q.stream.target 40 (by decide)
  have t := packet a q.stream.tag 48 (by decide)
  have l := packet t q.stream.list 56 (by decide)
  exact packet l q.stream.count 64 (by decide)

theorem copySafe (e : CallBoundary b s q) (ok : online q)
    (st : Stable (Contains (ptr s) q.extent) (copyMem b s q) m) :
    Stable (Rest s q) (spilled s) m :=
  thenWrite (payloadSafe e ok) (widen st (fun _ h => .inr (.inl h)))

theorem copyKeep (e : CallBoundary b s q) (st : Stable (Contains (ptr s) q.extent) n m)
    (j : Nat) (hj : j+8 ≤ 128) :
    Memory.read64 m (frame s+word j) = Memory.read64 n (frame s+word j) := by
  apply st.read64
  intro k hk
  exact e.stackApart _ (frameWord s j hj ⟨⟨k,hk⟩,rfl⟩)

theorem packKeep (_e : CallBoundary b s q) (reason : Memory.read64 m (frame s+40) = 4) :
    Memory.read64 (pack s q.stream m) (frame s+40) = 4 := by
  have h1 := reason
  have h2 := (readDisjoint (a:=frame s) (m:=m) 40 72 (by decide) (by decide) (by decide) (StreamOpen.conn q.stream)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 m (frame s+72) (StreamOpen.conn q.stream))) 40 80 (by decide) (by decide) (by decide) (q.stream.target)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 m (frame s+72) (StreamOpen.conn q.stream)) (frame s+80) (q.stream.target))) 40 88 (by decide) (by decide) (by decide) (q.stream.tag)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 m (frame s+72) (StreamOpen.conn q.stream)) (frame s+80) (q.stream.target)) (frame s+88) (q.stream.tag))) 40 96 (by decide) (by decide) (by decide) (q.stream.list)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+72) (StreamOpen.conn q.stream)) (frame s+80) (q.stream.target)) (frame s+88) (q.stream.tag)) (frame s+96) (q.stream.list))) 40 104 (by decide) (by decide) (by decide) (q.stream.count)).trans h5
  exact h6


end Libp2p.OnOpenStream.ARM64
