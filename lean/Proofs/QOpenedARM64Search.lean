import Proofs.QOpenedARM64Start
import Proofs.QOpenedARM64PathCheck
import Proofs.QOpenedARM64PathFind
import Proofs.QOpenedARM64LookupAgreement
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

local instance searchPlace : Stream.ARM64.Placement := streamPlacement

theorem search (e : CallBoundary b s q) (tag : q.tag ≠ 0) (d : Live s t (b+48))
    (mem : t.mem = saved s q) (x : arg t = ptr s) (y : t.readReg64 .x3 = q.tag) :
    ∃ u w v, Part b s q findPath t u ∧ Piece b s q u w .lookup ∧
      Part b s q checkPath w v ∧
      Live s v (if localSlot q = 0 then (b+264) else (b+72)) ∧
      v.mem = looked b s q ∧ v.readReg64 .x4 = localSlot q := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepFind e d mem (savedSafe s q) x y
  have args : lookupArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  have en := e.lookupEntry tag u args
  let v := invoke s (b+64) (ptr s) (frame s+56) (frame s+48) (lookupMem s q)
  let w := Stream.ARM64.finalState (b-78000) u q.streams
  obtain ⟨run,mem,pc,sp,_,fp,_⟩ := Stream.ARM64.serial en
  have env := (Stream.ARM64.effectsExact en).2
  have live : Live s w (b+64) := by
    refine ⟨pc.trans lr,(congrArg State.status env).trans held.running,sp.trans held.sp,
      fp.trans held.fp,env.trans held.env,?_⟩
    intro j hj ha hb hc
    exact (Stream.ARM64.abiExact en j (by omega)).trans (held.regs j hj ha hb hc)
  have result : w.mem = looked b s q :=
    mem.trans (peerAgreement u v q.streams memory held.sp p0 p1 p2 held.fp lr)
  obtain ⟨t,part2,d,m,h⟩ := stepCheck e live result (lookedSafe b s q) (lookupRead e)
  exact ⟨u,w,t,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.QOpened.ARM64
