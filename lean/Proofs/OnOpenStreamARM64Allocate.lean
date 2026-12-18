import Proofs.HeapAllocARM64Equal
import Proofs.OnOpenStreamARM64PathPrepare
import Proofs.OnOpenStreamARM64PathReserve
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

theorem allocateCall (e : CallBoundary b s q) (ok : online q) (d : Live s t (b+100))
    (mem : t.mem = connected b s q) (input : ptr t = ptr s) :
    ∃ u w v, Part b s q preparePath t u ∧ Piece b s q u w .allocate ∧
      Part b s q reservePath w v ∧
      Live s v (if allocation q = 0 then (b+272) else (b+152)) ∧
      v.mem = allocate b s q ∧ out v = allocation q := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepPrepare e d mem (connectedSafe b s q) input
  have passed : u.mem = allocMem b s q := memory
  have args : allocateArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  have en := e.allocateEntry ok u args
  obtain ⟨w,run,abi,_,mw,_⟩ := HeapAlloc.ARM64.verified en
  have live : Live s w (b+144) := by
    exact ⟨abi.1.trans lr,(congrArg State.status abi.2.1).trans held.running,
      (congrArg State.sp abi.2.1).trans held.sp,(abi.2.2 29 (by decide)).trans held.fp,
      abi.2.1.trans held.env,fun j hj ha hb hc => (abi.2.2 j hj).trans (held.regs j hj ha hb hc)⟩
  have result : w.mem = allocate b s q := by
    rw [mw,HeapAlloc.ARM64.result,passed]
    change HeapAlloc.expected Memory.write64 (ptr u) (out u) _ _ = _
    change ptr u = ptr s at p0
    change out u = frame s+56 at p2
    rw [p0,p2]
    rfl
  obtain ⟨v,reserve,d',final,h⟩ := stepReserve e live result (allocatedSafe e ok) (allocatedRead e ok)
  exact ⟨u,w,v,part,⟨args,en,run⟩,reserve,d',final,h⟩

end Libp2p.OnOpenStream.ARM64
