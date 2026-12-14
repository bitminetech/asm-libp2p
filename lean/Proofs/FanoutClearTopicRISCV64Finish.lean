import Requirements.FanoutClearTopicRISCV64Equal
import Proofs.FanoutClearTopicRISCV64Cursor
import Proofs.FanoutClearTopicRISCV64Return
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


theorem finish (e : Entry c p s) (saved : Saved c s)
    (h : Cursor c p s t saved.word c.request.peers (sitePC c.base 31)) :
    ∃ u, ClosedRun c p ([31,32,33,34,35,36,37,38].map (wrapperEvent c 0)) t u ∧
      Matches c p s u ∧ Restored c p s u := by
  let t32 := advanceRegister c.base 31 t .x10 0
  obtain ⟨r31,s32,l32,p32⟩ := setStatus e h.stable h.loaded h.atPC
  have sp32 : t32.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.live.stack
  have status32 : t32.regs.get? .x10 = some status := advanceKnown _ _ _ .x10 _ (by decide)
  let t33 := advanceRegister c.base 32 t32 .x20 (saved.word 4)
  obtain ⟨r32,s33,l33,p33⟩ := restoreOne e 4 (saved.word 4) s32 l32 p32 sp32 (h.snap.slots 4)
  have status33 : t33.regs.get? .x10 = some status :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans status32
  have sp33 : t33.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp32
  have old20_33 : t33.regs.get? .x20 = some (saved.word 4) :=
    advanceKnown c.base 32 t32 .x20 _ (by decide)
  let t34 := advanceRegister c.base 33 t33 .x19 (saved.word 3)
  obtain ⟨r33,s34,l34,p34⟩ := restoreOne e 3 (saved.word 3) s33 l33 p33 sp33 (h.snap.slots 3)
  have status34 : t34.regs.get? .x10 = some status :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans status33
  have sp34 : t34.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp33
  have old20_34 : t34.regs.get? .x20 = some (saved.word 4) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old20_33
  have old19_34 : t34.regs.get? .x19 = some (saved.word 3) :=
    advanceKnown c.base 33 t33 .x19 _ (by decide)
  let t35 := advanceRegister c.base 34 t34 .x18 (saved.word 2)
  obtain ⟨r34,s35,l35,p35⟩ := restoreOne e 2 (saved.word 2) s34 l34 p34 sp34 (h.snap.slots 2)
  have status35 : t35.regs.get? .x10 = some status :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans status34
  have sp35 : t35.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp34
  have old20_35 : t35.regs.get? .x20 = some (saved.word 4) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old20_34
  have old19_35 : t35.regs.get? .x19 = some (saved.word 3) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old19_34
  have old18_35 : t35.regs.get? .x18 = some (saved.word 2) :=
    advanceKnown c.base 34 t34 .x18 _ (by decide)
  let t36 := advanceRegister c.base 35 t35 .x9 (saved.word 1)
  obtain ⟨r35,s36,l36,p36⟩ := restoreOne e 1 (saved.word 1) s35 l35 p35 sp35 (h.snap.slots 1)
  have status36 : t36.regs.get? .x10 = some status :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans status35
  have sp36 : t36.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp35
  have old20_36 : t36.regs.get? .x20 = some (saved.word 4) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old20_35
  have old19_36 : t36.regs.get? .x19 = some (saved.word 3) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old19_35
  have old18_36 : t36.regs.get? .x18 = some (saved.word 2) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old18_35
  have old9_36 : t36.regs.get? .x9 = some (saved.word 1) :=
    advanceKnown c.base 35 t35 .x9 _ (by decide)
  let t37 := advanceRegister c.base 36 t36 .x1 (saved.word 0)
  obtain ⟨r36,s37,l37,p37⟩ := restoreOne e 0 (saved.word 0) s36 l36 p36 sp36 (h.snap.slots 0)
  have status37 : t37.regs.get? .x10 = some status :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans status36
  have sp37 : t37.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp36
  have old20_37 : t37.regs.get? .x20 = some (saved.word 4) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old20_36
  have old19_37 : t37.regs.get? .x19 = some (saved.word 3) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old19_36
  have old18_37 : t37.regs.get? .x18 = some (saved.word 2) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old18_36
  have old9_37 : t37.regs.get? .x9 = some (saved.word 1) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans old9_36
  have old1_37 : t37.regs.get? .x1 = some (saved.word 0) :=
    advanceKnown c.base 36 t36 .x1 _ (by decide)

  have link := old1_37.trans (congrArg some saved.link)
  obtain ⟨u,ret⟩ := returnToCaller e s37 l37 p37 sp37 link
  have snap : Snapshot c p s u saved.word c.request.peers := h.snap.transfer ret.memory
  have count := snap.count e (Nat.le_refl _)
  simp only [Input.remaining,Nat.sub_self] at count
  have other := ret.registers
  refine ⟨u,.next r31 (.next r32 (.next r33 (.next r34 (.next r35 (.next r36 ret.run))))),
    ⟨(other _ (by decide) (by decide) (by decide)).trans status37,count,snap.outside⟩,
    ret.pc,ret.stack,(other _ (by decide) (by decide) (by decide)).trans link,?_,?_,?_,?_,ret.stable⟩
  · exact (other _ (by decide) (by decide) (by decide)).trans (old9_37.trans saved.x9.symm)
  · exact (other _ (by decide) (by decide) (by decide)).trans (old18_37.trans saved.x18.symm)
  · exact (other _ (by decide) (by decide) (by decide)).trans (old19_37.trans saved.x19.symm)
  · exact (other _ (by decide) (by decide) (by decide)).trans (old20_37.trans saved.x20.symm)

theorem execution (i : Initial c p s) :
    ∃ u, ClosedRun c p (fullTrace c) s u ∧ Matches c p s u ∧ Restored c p s u := by
  obtain ⟨a,b,d,f,sa,sb,sd,sf⟩ := i.saved
  let saved : Saved c s := ⟨fun j => match j.val with
    | 0 => c.returnPC | 1 => a | 2 => b | 3 => d | _ => f,rfl,sa,sb,sd,sf⟩
  have e := i.toEntry
  obtain ⟨t,walk,h⟩ := scan e saved (Nat.le_refl _)
  obtain ⟨v,test,hv⟩ := Cursor.test e h (Nat.le_refl _)
  simp only [branchTarget,Nat.lt_irrefl,if_false] at hv
  obtain ⟨u,path,post⟩ := finish e saved hv
  exact ⟨u,walk.append (test.append path),post⟩

end Libp2p.FanoutClearTopic.RISCV64
