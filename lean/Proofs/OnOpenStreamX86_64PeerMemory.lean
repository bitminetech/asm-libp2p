import Proofs.PeerX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

local instance : Peer.X86_64.Placement := peerPlacement

def early (s : Cpu) (x : Word) := scratch s x ∨ nested s x
def lookupWrites (s : Cpu) (x : Word) :=
  Region (frame s+88) 8 x ∨ Region (link s) 8 x ∨ nested s x

theorem earlyRead (e : Boundary r b s q) (st : Stable (early s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.extent) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  apply st.read
  intro x hx
  have h := sub i hi hx
  rintro (g|g)
  · exact e.stackApart _ g h
  · exact (e.privateStack _ g).2 h

theorem starting (s : Cpu) : Stable (early s) s.mem (saved s) :=
  wrote (weaken (savedAll s) (Q:=early s) (fun _ h => .inl (.inl h)))
    (p:=frame s+56) (v:=6) (fun _ h => .inl (.inl (sub 56 (by decide) h)))

theorem firstImage (b : Word) (s : Cpu) : Stable (early s) s.mem (write (saved s) (link s) (b+48)) :=
  wrote (starting s) (p:=link s) (v:=b+48) (fun _ h => .inl (.inr h))

theorem firstSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (write (saved s) (link s) (b+48)) :=
  linkRest (savedSafe s q) (b+48)

theorem lookupResult (e : Boundary r b s q) :
    Peer.X86_64.result (invoke s (b+48) (arg s+16) (frame s+88) (saved s)) q.peers = peer q := by
  have k := (headerRead e (firstSafe b s q) 16 (by omega)).trans e.fields.handle
  change word (Peer.lookup q.peers (fun x => read (write (saved s) (link s) (b+48)) (ptr s+word x))
    (read (write (saved s) (link s) (b+48)) (arg s+word 16))) = peer q
  rw [k]
  apply peerRead
  intro j hj
  apply Eq.trans _ (e.fields.headers _ hj)
  apply earlyRead e (firstImage b s)
  have g := e.valid.peers.inState
  unfold Peer.stride at g
  omega


end Libp2p.OnOpenStream.X86_64
