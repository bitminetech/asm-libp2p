import Proofs.QOpenedARM64LookupMemory
namespace Libp2p.QOpened.ARM64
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

theorem lookedSafe (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (looked b s q) := by
  apply thenWrite (packet (savedSafe s q) q.tag 16 (by decide))
  apply widen (lookupStable b s q)
  rintro x (h|h)
  · left
    apply subrange (n:=8) 8 (by decide)
    simpa [word,BitVec.add_assoc] using h

  · exact .inr (.inr (.inr h))

theorem afterSearch (b : Word) (s : State) (q : Request) :
    Stable (early s) s.mem (looked b s q) := by
  apply thenWrite (starting s q)
  apply widen (lookupStable b s q)
  rintro x (h|h)
  · exact .inl (frameWord s 48 (by decide) h)

  · exact .inr h

local instance lookupPlace : Stream.ARM64.Placement := streamPlacement

theorem peerAgreement (u v : State) (g : Stream.Geometry)
    (mem : u.mem = v.mem) (stack : u.sp = v.sp) (p : arg u = arg v) (key : ptr u = ptr v) (dest : out u = out v) (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    Stream.ARM64.finalMemory u g = Stream.ARM64.finalMemory v g := by
  change u.readReg64 .x0 = v.readReg64 .x0 at p
  change u.readReg64 .x1 = v.readReg64 .x1 at key
  change u.readReg64 Slot.ARM64.x2 = v.readReg64 Slot.ARM64.x2 at dest
  have spill : Stream.ARM64.spill u = Stream.ARM64.spill v := by
    funext m i
    simp only [Stream.ARM64.spill,Stream.ARM64.slot,Stream.ARM64.saved,Stream.ARM64.frame,Stream.ARM64.node,Stream.ARM64.output,mem,stack,p,dest,fp,lr]
  simp only [Stream.ARM64.finalMemory,Stream.ARM64.spent,spill,Stream.ARM64.slot,Stream.ARM64.saved,Stream.ARM64.frame,Stream.ARM64.result,Stream.ARM64.node,Stream.ARM64.input,Stream.ARM64.output,Stream.ARM64.headerAt,Stream.ARM64.handle,mem,stack,p,key,dest,fp,lr]

end Libp2p.QOpened.ARM64
