import Proofs.GossipPeerUpARM64Attempt
import Proofs.DwRingARM64Equal
import Proofs.StreamIndexARM64Equal
import Proofs.GossipPeerUpARM64Reads
namespace Libp2p.GossipPeerUp.ARM64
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



theorem lookupReturn (e : CallBoundary b s q) (args : lookupArgs b s u q)
    (held : Live s u (b-3840)) :
    ∃ t, Piece b s q u t .lookup ∧ Live s t (b+64) ∧ t.mem = located b s q := by
  have en := e.lookupEntry u args
  obtain ⟨t,steps,run,_,pc,sp,status,_,memory,env,keep⟩ := DwRing.ARM64.executes _ _ en
  have site := args.1
  have live : Live s t (b+64) := by
    refine ⟨pc.trans site.ret,status.trans site.running,sp.trans site.sp,
      (keep 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro j hj j1 j2 j3
    refine (keep j ?_).trans (held.regs j hj j1 j2 j3)
    have ne (i : BitVec 5) (h : i.toNat < 16) : j ≠ i := by intro eq; subst j; omega
    simp [ne 0#5 (by decide),ne 1#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide)]
  refine ⟨t,⟨args,en,run,steps⟩,live,?_⟩
  have table : DwRing.ARM64.tableStart u = word q.rings := by
    change Memory.read64 u.mem (ptr u+1480) = _
    rw [site.mem,site.state]
    exact lookupTable e
  have key : DwRing.ARM64.peerIndex u = word q.index := by
    change Memory.read64 u.mem (arg u) = _
    rw [site.mem,site.input]
    exact lookupKey e
  have slots : DwRing.ARM64.ringSlots u = word q.width := by
    change Memory.read64 u.mem (ptr u+1176) = _
    rw [site.mem,site.state]
    exact e.resetFields
  have value : DwRing.ARM64.resultOffset u = ring q := by
    unfold DwRing.ARM64.resultOffset
    rw [table,slots,key]
    exact encodeRing q
  rw [memory]
  change Memory.write64 u.mem (out u) (DwRing.ARM64.resultOffset u) = _
  rw [site.mem,args.2,value]
  rfl

theorem resolveReturn (e : CallBoundary b s q) (nz : opened q ≠ 0) (args : resolveArgs b s u q)
    (held : Live s u (b-22880)) :
    ∃ t, Piece b s q u t .resolve ∧ Live s t (b+228) ∧ t.mem = resolved b s q := by
  have en := e.resolveEntry nz u args
  obtain ⟨t,steps,run,_,pc,sp,status,_,memory,env,keep⟩ := StreamIndex.ARM64.executes _ _ en
  have site := args.1
  have live : Live s t (b+228) := by
    refine ⟨pc.trans site.ret,status.trans site.running,sp.trans site.sp,
      (keep 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro j hj j1 j2 j3
    refine (keep j ?_).trans (held.regs j hj j1 j2 j3)
    have ne (i : BitVec 5) (h : i.toNat < 16) : j ≠ i := by intro eq; subst j; omega
    simp [ne 0#5 (by decide),ne 1#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide)]
  refine ⟨t,⟨args,en,run,steps⟩,live,?_⟩
  have table : StreamIndex.ARM64.tableStart u = word q.stream.table.streams.offset := by
    change Memory.read64 u.mem (ptr u+1312) = _
    rw [site.mem,site.state]
    exact e.streamTable nz
  have key : StreamIndex.ARM64.inputOffset u = opened q := by
    change Memory.read64 u.mem (arg u) = _
    rw [site.mem,site.input]

    exact openingValue b s q
  have value : StreamIndex.ARM64.resultIndex u = indexOf q := by
    unfold StreamIndex.ARM64.resultIndex
    rw [table,key,indexBase e.valid]
    rfl
  rw [memory]
  change Memory.write64 u.mem (out u) (StreamIndex.ARM64.resultIndex u) = _
  rw [site.mem,args.2,value]
  rfl

end Libp2p.GossipPeerUp.ARM64
