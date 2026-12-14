import Proofs.GossipInReadyRISCV64Memory
import Proofs.GossipInReadyRISCV64ThroughStream
import Proofs.GossipInReadyRISCV64ThroughPeer
import Proofs.GossipInReadyRISCV64Return
import Proofs.GossipInReadyRISCV64Schedule

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

theorem execution (init : Initial c p s) :
    ∃ t, ClosedRun c p (fullTrace c) s t ∧ Matches c p s t ∧ Restored c p s t := by
  have e := init.toEntry
  obtain ⟨t5,first,snap5,pc5,sp5⟩ := throughStream e
  obtain ⟨t14,second,snap14,pc14,sp⟩ := throughPeer e snap5 pc5 sp5
  obtain ⟨t15,edge15,st15,img15,pc15,mem15,val15,keep15⟩ :=
    loadAt15 e snap14.stable snap14.loaded pc14
      (sp)
      (snap14.word e (by decide) 5 (by decide))
  have snap15 := snap14.advance st15 mem15
  obtain ⟨t16,edge16,st16,img16,pc16,mem16,val16,keep16⟩ :=
    loadAt16 e st15 img15 pc15
      ((keep15 .x2 (by decide) (by decide) (by decide)).trans (sp))
      (snap15.word e (by decide) 1 (by decide))
  have snap16 := snap15.advance st16 mem16
  obtain ⟨t17,edge17,st17,img17,pc17,mem17,val17,keep17⟩ :=
    arithAt17 e st16 img16 pc16
      ((keep16 .x5 (by decide) (by decide) (by decide)).trans (val15))
      val16
  have snap17 := snap16.advance st17 mem17
  obtain ⟨t18,edge18,st18,img18,pc18,mem18,val18,keep18⟩ :=
    loadAt18 e st17 img17 pc17
      ((keep17 .x2 (by decide) (by decide) (by decide)).trans ((keep16 .x2 (by decide) (by decide) (by decide)).trans ((keep15 .x2 (by decide) (by decide) (by decide)).trans (sp))))
      (snap17.word e (by decide) 3 (by decide))
  have snap18 := snap17.advance st18 mem18
  obtain ⟨t19,edge19,st19,img19,pc19,mem19,keep19⟩ :=
    storeAt19 e st18 img18 pc18
      ((keep18 .x5 (by decide) (by decide) (by decide)).trans (val17))
      val18
  have same19 : t19.mem = (inboundWritten c p s).mem :=
    mem19.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ snap18.memory)
  obtain ⟨t20,edge20,st20,img20,pc20,mem20,val20,keep20⟩ :=
    loadAt20 e st19 img19 pc19
      ((keep19 .x5 (by decide) (by decide)).trans ((keep18 .x5 (by decide) (by decide) (by decide)).trans (val17)))
      (flagsOriginal e snap18 same19)
  obtain ⟨t21,edge21,st21,img21,pc21,mem21,val21,keep21⟩ :=
    arithAt21 e st20 img20 pc20
      val20
  obtain ⟨t22,edge22,st22,img22,pc22,mem22,keep22⟩ :=
    storeAt22 e st21 img21 pc21
      ((keep21 .x5 (by decide) (by decide) (by decide)).trans ((keep20 .x5 (by decide) (by decide) (by decide)).trans ((keep19 .x5 (by decide) (by decide)).trans ((keep18 .x5 (by decide) (by decide) (by decide)).trans (val17)))))
      val21
  let t23 := advanceRegister c.base 23 t22 .x10 0
  obtain ⟨edge23,st23,img23,pc23⟩ := setStatus e st22 img22 pc22
  have same23 : t23.mem = (referenceMemory c p s).mem := by
    rw [refForm]
    exact mem22.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _
      (mem21.trans (mem20.trans same19)))
  have keep23 (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x10) :
      t23.regs.get? r = t22.regs.get? r := advanceRegOther _ _ _ _ _ a b d
  have val23 := advanceKnown c.base 23 t22 .x10 0 (by decide)
  obtain ⟨t24,edge24,st24,img24,pc24,mem24,val24,keep24⟩ :=
    loadAt24 e st23 img23 pc23
      ((keep23 .x2 (by decide) (by decide) (by decide)).trans ((keep22 .x2 (by decide) (by decide)).trans ((keep21 .x2 (by decide) (by decide) (by decide)).trans ((keep20 .x2 (by decide) (by decide) (by decide)).trans ((keep19 .x2 (by decide) (by decide)).trans ((keep18 .x2 (by decide) (by decide) (by decide)).trans ((keep17 .x2 (by decide) (by decide) (by decide)).trans ((keep16 .x2 (by decide) (by decide) (by decide)).trans ((keep15 .x2 (by decide) (by decide) (by decide)).trans (sp))))))))))
      (savedReturn e snap18 same23)
  obtain ⟨u,last⟩ := returnToCaller e st24 img24 pc24
    ((keep24 .x2 (by decide) (by decide) (by decide)).trans ((keep23 .x2 (by decide) (by decide) (by decide)).trans ((keep22 .x2 (by decide) (by decide)).trans ((keep21 .x2 (by decide) (by decide) (by decide)).trans ((keep20 .x2 (by decide) (by decide) (by decide)).trans ((keep19 .x2 (by decide) (by decide)).trans ((keep18 .x2 (by decide) (by decide) (by decide)).trans ((keep17 .x2 (by decide) (by decide) (by decide)).trans ((keep16 .x2 (by decide) (by decide) (by decide)).trans ((keep15 .x2 (by decide) (by decide) (by decide)).trans (sp))))))))))) val24
  have suffixRun : ClosedRun c p ([15,16,17,18,19,20,21,22,23,24,25,26].map (wrapperEvent c)) t14 u :=
    .next edge15 (.next edge16 (.next edge17 (.next edge18 (.next edge19 (.next edge20 (.next edge21 (.next edge22 (.next edge23 (.next edge24 (last.run))))))))))
  have finalMem := last.memory.trans (mem24.trans same23)
  refine ⟨u,?_,⟨(last.registers .x10 (by decide) (by decide) (by decide)).trans
      ((keep24 .x10 (by decide) (by decide) (by decide)).trans (val23)),finalMem,values e finalMem⟩,
    last.pc,last.stack,(last.registers .x1 (by decide) (by decide) (by decide)).trans val24,last.stable⟩
  simpa only [fullTrace,List.append_assoc] using (first.append second).append suffixRun

end Libp2p.GossipInReady.RISCV64
