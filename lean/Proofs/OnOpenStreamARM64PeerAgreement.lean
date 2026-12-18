import Proofs.OnOpenStreamARM64BeforeAlloc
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

local instance lookupPlace : Peer.ARM64.Placement := peerPlacement

theorem peerAgreement (u v : State) (g : Peer.Geometry)
    (mem : u.mem = v.mem) (stack : u.sp = v.sp) (p : ptr u = ptr v) (key : arg u = arg v) (dest : out u = out v) (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    Peer.ARM64.finalMemory u g = Peer.ARM64.finalMemory v g := by
  change u.readReg64 .x0 = v.readReg64 .x0 at p
  change u.readReg64 .x1 = v.readReg64 .x1 at key
  change u.readReg64 Slot.ARM64.x2 = v.readReg64 Slot.ARM64.x2 at dest
  have spill : Peer.ARM64.spill u = Peer.ARM64.spill v := by
    funext m i
    simp only [Peer.ARM64.spill,Peer.ARM64.slot,Peer.ARM64.saved,Peer.ARM64.frame,Peer.ARM64.node,Peer.ARM64.output,mem,stack,p,dest,fp,lr]
  simp only [Peer.ARM64.finalMemory,Peer.ARM64.leafMemory,Peer.ARM64.spent,spill,Peer.ARM64.slot,Peer.ARM64.saved,Peer.ARM64.frame,Peer.ARM64.rawResult,Peer.ARM64.result,Peer.ARM64.node,Peer.ARM64.input,Peer.ARM64.output,Peer.ARM64.headerAt,Peer.ARM64.handle,mem,stack,p,key,dest,fp,lr]

end Libp2p.OnOpenStream.ARM64
