import Proofs.GossipInReadyRISCV64Peer
import Proofs.GossipInReadyRISCV64PeerJump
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

theorem throughPeer {t5 : Machine} (e : Entry c p s)
    (snap5 : StateAt c p s t5 4) (pc5 : t5.regs.get? .PC = some (sitePC c.base 6))
    (sp : t5.regs.get? .x2 = some c.frameBase) :
    ∃ u, ClosedRun c p ([6,7,8,9,10,11,12,13,14].map (wrapperEvent c) ++
      (PeerAt.RISCV64.trace c.peerCall).map (peerEvent c.base)) t5 u ∧
      StateAt c p s u 6 ∧ u.regs.get? .PC = some (sitePC c.base 15) ∧
      u.regs.get? .x2 = some c.frameBase := by
  obtain ⟨t6,edge6,st6,_,pc6,mem6,val6,keep6⟩ :=
    loadAt6 e snap5.stable snap5.loaded pc5
      (sp)
      (snap5.word e (by decide) 1 (by decide))
  have snap6 := snap5.advance st6 mem6
  obtain ⟨t7,edge7,st7,_,pc7,mem7,val7,keep7⟩ :=
    loadAt7 e snap6.stable snap6.loaded pc6
      ((keep6 .x2 (by decide) (by decide) (by decide)).trans (sp))
      (snap6.word e (by decide) 2 (by decide))
  have snap7 := snap6.advance st7 mem7
  obtain ⟨t8,edge8,st8,_,pc8,mem8,val8,keep8⟩ :=
    loadAt8 e snap7.stable snap7.loaded pc7
      val7
      (snap7.query e (by decide))
  have snap8 := snap7.advance st8 mem8
  obtain ⟨t9,edge9,st9,_,pc9,mem9,val9,keep9⟩ :=
    arithAt9 e snap8.stable snap8.loaded pc8
      val8
      ((keep8 .x10 (by decide) (by decide) (by decide)).trans ((keep7 .x10 (by decide) (by decide) (by decide)).trans (val6)))
  have snap9 := snap8.advance st9 mem9
  obtain ⟨t10,edge10,st10,_,pc10,mem10,val10,keep10⟩ :=
    loadAt10 e snap9.stable snap9.loaded pc9
      val9
      (snap9.state e (by decide) _ (streamPeerWithin e.geometry))
  have snap10 := snap9.advance st10 mem10
  obtain ⟨t11,edge11,st11,_,pc11,mem11,keep11⟩ :=
    storeAt11 e snap10.stable snap10.loaded pc10
      ((keep10 .x2 (by decide) (by decide) (by decide)).trans ((keep9 .x2 (by decide) (by decide) (by decide)).trans ((keep8 .x2 (by decide) (by decide) (by decide)).trans ((keep7 .x2 (by decide) (by decide) (by decide)).trans ((keep6 .x2 (by decide) (by decide) (by decide)).trans (sp))))))
      val10
  have snap11 := snap10.save e (by decide) st11 mem11
  obtain ⟨t12,edge12,st12,_,pc12,mem12,val12,keep12⟩ :=
    arithAt12 e snap11.stable snap11.loaded pc11
      ((keep11 .x2 (by decide) (by decide)).trans ((keep10 .x2 (by decide) (by decide) (by decide)).trans ((keep9 .x2 (by decide) (by decide) (by decide)).trans ((keep8 .x2 (by decide) (by decide) (by decide)).trans ((keep7 .x2 (by decide) (by decide) (by decide)).trans ((keep6 .x2 (by decide) (by decide) (by decide)).trans (sp)))))))
  have snap12 := snap11.advance st12 mem12
  obtain ⟨t13,edge13,st13,_,pc13,mem13,val13,keep13⟩ :=
    arithAt13 e snap12.stable snap12.loaded pc12
      ((keep12 .x2 (by decide) (by decide) (by decide)).trans ((keep11 .x2 (by decide) (by decide)).trans ((keep10 .x2 (by decide) (by decide) (by decide)).trans ((keep9 .x2 (by decide) (by decide) (by decide)).trans ((keep8 .x2 (by decide) (by decide) (by decide)).trans ((keep7 .x2 (by decide) (by decide) (by decide)).trans ((keep6 .x2 (by decide) (by decide) (by decide)).trans (sp))))))))
  have snap13 := snap12.advance st13 mem13
  obtain ⟨edge14,st14,_⟩ := jumpToPeer e snap13.stable snap13.loaded pc13
  have snap14 : StateAt c p s (peerJump c t13) 5 := snap13.advance st14 rfl
  have eq := peerJumpOther c t13
  obtain ⟨u,call,after,pc,stack⟩ := invokePeer e snap14 (read_put _ _ _)
    ((eq .x2 (by decide) (by decide) (by decide)).trans ((keep13 .x2 (by decide) (by decide) (by decide)).trans ((keep12 .x2 (by decide) (by decide) (by decide)).trans ((keep11 .x2 (by decide) (by decide)).trans ((keep10 .x2 (by decide) (by decide) (by decide)).trans ((keep9 .x2 (by decide) (by decide) (by decide)).trans ((keep8 .x2 (by decide) (by decide) (by decide)).trans ((keep7 .x2 (by decide) (by decide) (by decide)).trans ((keep6 .x2 (by decide) (by decide) (by decide)).trans (sp))))))))))
    ((eq .x10 (by decide) (by decide) (by decide)).trans ((keep13 .x10 (by decide) (by decide) (by decide)).trans ((keep12 .x10 (by decide) (by decide) (by decide)).trans ((keep11 .x10 (by decide) (by decide)).trans ((keep10 .x10 (by decide) (by decide) (by decide)).trans ((keep9 .x10 (by decide) (by decide) (by decide)).trans ((keep8 .x10 (by decide) (by decide) (by decide)).trans ((keep7 .x10 (by decide) (by decide) (by decide)).trans (val6)))))))))
    ((eq .x11 (by decide) (by decide) (by decide)).trans ((keep13 .x11 (by decide) (by decide) (by decide)).trans (val12)))
    ((eq .x12 (by decide) (by decide) (by decide)).trans val13)
    ((read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _))
  have prefixRun : ClosedRun c p ([6,7,8,9,10,11,12,13,14].map (wrapperEvent c)) t5 (peerJump c t13) :=
    .next edge6 (.next edge7 (.next edge8 (.next edge9 (.next edge10 (.next edge11 (.next edge12 (.next edge13 (.next edge14 (.done _)))))))))
  exact ⟨u,prefixRun.append call,after,pc,stack⟩

end Libp2p.GossipInReady.RISCV64
