import Proofs.FieldBytesARM64Invariant
namespace Libp2p.FieldBytes.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def EndReady (b : Word) (s t : State) (q : Request) (o : Slice) :=
  Frame s t q ∧ t.pc = b+380 ∧
  r64 t .x4 = o.start ∧ r64 t .x5 = o.length ∧ t.mem = s.mem ∧ Kept s t

def After (b : Word) (s t : State) (q : Request) (o : Response) : Option Slice → Prop
  | none => Inv b s t q o.next.toNat (.scan 0 0 0)
  | some v => EndReady b s t q v

def SelectCheck (b : Word) (s t : State) (q : Request) (o : Response)
    (d : Decision) (v : Option Slice) :=
  let xs := decidePath d
  Located b t xs ∧ trace b t xs = xs.map (event b s q 0) ∧
  After b s (roll b t xs) q o v

end Libp2p.FieldBytes.ARM64
