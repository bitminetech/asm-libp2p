import Proofs.GossipInReadyRISCV64Stream
import Proofs.GossipInReadyRISCV64StreamJump
import Proofs.GossipInReadyRISCV64Arithmetic
import Proofs.GossipInReadyRISCV64InboundSteps

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

theorem throughStream (e : Entry c p s) :
    ∃ u, ClosedRun c p ([0,1,2,3,4,5].map (wrapperEvent c) ++
      (StreamIndex.RISCV64.trace c.streamCall).map (streamEvent c.base)) s u ∧
      StateAt c p s u 4 ∧ u.regs.get? .PC = some (sitePC c.base 6) ∧
      u.regs.get? .x2 = some c.frameBase := by
  let t0 := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨edge0,st0,code0,pc0,sp⟩ := initialStack e
  have snap0 : StateAt c p s t0 0 := ⟨st0,code0,rfl⟩
  have keep0 (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x2) :
      t0.regs.get? r = s.regs.get? r := advanceRegOther _ _ _ _ _ a b d
  obtain ⟨t1,edge1,st1,_,pc1,mem1,keep1⟩ :=
    storeAt1 e snap0.stable snap0.loaded pc0
      (sp)
      ((keep0 .x1 (by decide) (by decide) (by decide)).trans (e.link))
  have snap1 := snap0.save e (by decide) st1 mem1
  obtain ⟨t2,edge2,st2,_,pc2,mem2,keep2⟩ :=
    storeAt2 e snap1.stable snap1.loaded pc1
      ((keep1 .x2 (by decide) (by decide)).trans (sp))
      ((keep1 .x10 (by decide) (by decide)).trans ((keep0 .x10 (by decide) (by decide) (by decide)).trans (e.stateArg)))
  have snap2 := snap1.save e (by decide) st2 mem2
  obtain ⟨t3,edge3,st3,_,pc3,mem3,keep3⟩ :=
    storeAt3 e snap2.stable snap2.loaded pc2
      ((keep2 .x2 (by decide) (by decide)).trans ((keep1 .x2 (by decide) (by decide)).trans (sp)))
      ((keep2 .x11 (by decide) (by decide)).trans ((keep1 .x11 (by decide) (by decide)).trans ((keep0 .x11 (by decide) (by decide) (by decide)).trans (e.inputArg))))
  have snap3 := snap2.save e (by decide) st3 mem3
  obtain ⟨t4,edge4,st4,_,pc4,mem4,val4,keep4⟩ :=
    arithAt4 e snap3.stable snap3.loaded pc3
      ((keep3 .x2 (by decide) (by decide)).trans ((keep2 .x2 (by decide) (by decide)).trans ((keep1 .x2 (by decide) (by decide)).trans (sp))))
  have snap4 := snap3.advance st4 mem4
  obtain ⟨edge5,st5,_⟩ := jumpToStream e snap4.stable snap4.loaded pc4
  have snap5 : StateAt c p s (streamJump c t4) 3 := snap4.advance st5 rfl
  have eq := streamJumpOther c t4
  obtain ⟨u,call,after,pc,stack⟩ := invokeStream e snap5 (read_put _ _ _)
    ((eq .x2 (by decide) (by decide) (by decide)).trans ((keep4 .x2 (by decide) (by decide) (by decide)).trans ((keep3 .x2 (by decide) (by decide)).trans ((keep2 .x2 (by decide) (by decide)).trans ((keep1 .x2 (by decide) (by decide)).trans (sp))))))
    ((eq .x10 (by decide) (by decide) (by decide)).trans ((keep4 .x10 (by decide) (by decide) (by decide)).trans ((keep3 .x10 (by decide) (by decide)).trans ((keep2 .x10 (by decide) (by decide)).trans ((keep1 .x10 (by decide) (by decide)).trans ((keep0 .x10 (by decide) (by decide) (by decide)).trans (e.stateArg)))))))
    ((eq .x11 (by decide) (by decide) (by decide)).trans ((keep4 .x11 (by decide) (by decide) (by decide)).trans ((keep3 .x11 (by decide) (by decide)).trans ((keep2 .x11 (by decide) (by decide)).trans ((keep1 .x11 (by decide) (by decide)).trans ((keep0 .x11 (by decide) (by decide) (by decide)).trans (e.inputArg)))))))
    ((eq .x12 (by decide) (by decide) (by decide)).trans val4)
    ((read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _))
  have prefixRun : ClosedRun c p ([0,1,2,3,4,5].map (wrapperEvent c)) s (streamJump c t4) :=
    .next edge0 (.next edge1 (.next edge2 (.next edge3 (.next edge4 (.next edge5 (.done _))))))
  exact ⟨u,prefixRun.append call,after,pc,stack⟩

end Libp2p.GossipInReady.RISCV64
