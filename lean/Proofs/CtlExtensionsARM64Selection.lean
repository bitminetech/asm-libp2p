import Proofs.CtlExtensionsARM64Invariant
namespace Libp2p.CtlExtensions.ARM64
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


def EndReady (b : Word) (s t : State) (q : Request) (v : Word) :=
  Frame s t q ∧ t.pc = b+372 ∧
  r64 t .x2 = v ∧ t.mem = s.mem ∧ Kept s t

def After (b : Word) (s t : State) (q : Request) (o : Response) (prev : Word) : Option Word → Prop
  | none => EndReady b s t q prev
  | some v => Inv v b s t q o.next.toNat (.scan 0 0 0)

end Libp2p.CtlExtensions.ARM64
