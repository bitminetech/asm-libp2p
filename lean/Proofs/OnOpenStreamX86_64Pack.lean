import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Slots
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

theorem packSafe (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (pack s q.stream m) := by
  have c := packet st (StreamOpen.conn q.stream) 32 (by decide)
  have a := packet c q.stream.target 40 (by decide)
  have t := packet a q.stream.tag 48 (by decide)
  have l := packet t q.stream.list 56 (by decide)
  exact packet l q.stream.count 64 (by decide)

theorem copySafe (e : Boundary r b s q) (ok : online q)
    (st : Stable (Region (ptr s) q.extent) (write (copyMem b s q) (link s) (b+258)) m) :
    Stable (Rest s q) (spilled s) m :=
  chain (payloadSafe e ok) (weaken st (fun _ h => .inr (.inr (.inl h))))

theorem copyKeep (e : Boundary r b s q) (st : Stable (Region (ptr s) q.extent) n m)
    (j : Nat) (hj : j+8 ≤ 152) :
    read m (frame s+word j) = read n (frame s+word j) := by
  exact st.read (fun _ h => e.stackApart _ (.inl (sub j hj h)))

theorem packKeep (e : Boundary r b s q) (reason : read m (frame s+56) = 4) :
    read (write (pack s q.stream m) (link s) (b+337)) (frame s+56) = 4 := by
  have h0 := readLink (m:=(write (write (write (write (write m (frame s+88) (StreamOpen.conn q.stream)) (frame s+96) (q.stream.target)) (frame s+104) (q.stream.tag)) (frame s+112) (q.stream.list)) (frame s+120) (q.stream.count))) e 56 (by decide) (b+337)
  have h1 := reason
  have h2 := (readDisjoint (a:=frame s) (m:=m) 56 88 (by decide) (by decide) (by decide) (StreamOpen.conn q.stream)).trans h1
  have h3 := (readDisjoint (a:=frame s) (m:=(write m (frame s+88) (StreamOpen.conn q.stream))) 56 96 (by decide) (by decide) (by decide) (q.stream.target)).trans h2
  have h4 := (readDisjoint (a:=frame s) (m:=(write (write m (frame s+88) (StreamOpen.conn q.stream)) (frame s+96) (q.stream.target))) 56 104 (by decide) (by decide) (by decide) (q.stream.tag)).trans h3
  have h5 := (readDisjoint (a:=frame s) (m:=(write (write (write m (frame s+88) (StreamOpen.conn q.stream)) (frame s+96) (q.stream.target)) (frame s+104) (q.stream.tag))) 56 112 (by decide) (by decide) (by decide) (q.stream.list)).trans h4
  have h6 := (readDisjoint (a:=frame s) (m:=(write (write (write (write m (frame s+88) (StreamOpen.conn q.stream)) (frame s+96) (q.stream.target)) (frame s+104) (q.stream.tag)) (frame s+112) (q.stream.list))) 56 120 (by decide) (by decide) (by decide) (q.stream.count)).trans h5
  exact h0.trans h6


end Libp2p.OnOpenStream.X86_64
