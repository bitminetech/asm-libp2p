import Proofs.PeerScoreRISCV64Slots
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def saveEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame + word 0,8)),
   event c.base 2 (some (c.frame + word 8,8)),
   event c.base 3 (some (c.frame + word 16,8)),
   event c.base 4 (some (c.frame + word 24,8)),
   event c.base 5 (some (c.frame + word 32,8)),
   event c.base 6 (some (c.frame + word 40,8)),
   event c.base 7 (some (c.frame + word 48,8)),
   event c.base 8 (some (c.frame + word 56,8)),
   event c.base 9 (some (c.frame + word 64,8)),
   event c.base 10 (some (c.frame + word 72,8)),
   event c.base 11 (some (c.frame + word 80,8)),
   event c.base 12 (some (c.frame + word 88,8)),
   event c.base 13 (some (c.frame + word 96,8))]

theorem enter (e : Boundary c p s) (f : File) :
    ∃ t, Segment c.base c.caller s f (saveEvents c) t f ∧ Live c p s t 14 ∧ Frame c p s t ∧
      t.regs.get? .x10 = some c.a.state ∧ t.regs.get? .x11 = some c.a.peer ∧
      t.regs.get? .x12 = some c.a.now ∧ t.regs.get? .x13 = some c.a.output := by
  have l0 : Live c p s s 0 := by
    refine ⟨.refl _ _,e.image,?_⟩
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero];exact e.pc
  have ex := MplexHeader.RISCV64.execute_stack_adjust (prepared c.base 0 s) c.stack (3920#12)
    ((prepare_read (by decide)).trans e.stackPtr)
  have adjust : c.stack + (3920#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  obtain ⟨t1,r0,l1,k0,sp1⟩ := l0.assign (j:=1) e f .x2 c.frame rfl (by decide) (by decide) rfl rfl
    (fun g => integer_run g _ ex)
  have same1 := (Same.refl c p s).later k0.mem
  have h1 : t1.regs.get? .x1 = some c.caller := by
    rw [k0.gpr _ (by decide) (by decide)]
    exact e.returnPtr
  obtain ⟨t2,r1,l2,slot1,k1⟩ := l1.slotStore (b:=2) (x:=c.caller) e f sp1
    (.Regidx 1) 0 0 (by decide) (by decide) rfl rfl
    (ConnHandle.RISCV64.read_x1 _ _ ((prepare_read (by decide)).trans h1)) rfl
  have sp2 := (k1 .x2 (by decide)).trans sp1
  have same2 := slot1.same e same1
  obtain ⟨x8,known8⟩ := e.saved .x8 (by decide)
  have h2 : t2.regs.get? .x8 = some x8 := by
    rw [k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known8
  obtain ⟨t3,r2,l3,slot2,k2⟩ := l2.slotStore (b:=3) (x:=x8) e f sp2
    (.Regidx 8) 8 8 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg8 _ _ ((prepare_read (by decide)).trans h2)) rfl
  have sp3 := (k2 .x2 (by decide)).trans sp2
  have same3 := slot2.same e same2
  obtain ⟨x9,known9⟩ := e.saved .x9 (by decide)
  have h3 : t3.regs.get? .x9 = some x9 := by
    rw [k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known9
  obtain ⟨t4,r3,l4,slot3,k3⟩ := l3.slotStore (b:=4) (x:=x9) e f sp3
    (.Regidx 9) 16 16 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg9 _ _ ((prepare_read (by decide)).trans h3)) rfl
  have sp4 := (k3 .x2 (by decide)).trans sp3
  have same4 := slot3.same e same3
  obtain ⟨x18,known18⟩ := e.saved .x18 (by decide)
  have h4 : t4.regs.get? .x18 = some x18 := by
    rw [k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known18
  obtain ⟨t5,r4,l5,slot4,k4⟩ := l4.slotStore (b:=5) (x:=x18) e f sp4
    (.Regidx 18) 24 24 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg18 _ _ ((prepare_read (by decide)).trans h4)) rfl
  have sp5 := (k4 .x2 (by decide)).trans sp4
  have same5 := slot4.same e same4
  obtain ⟨x19,known19⟩ := e.saved .x19 (by decide)
  have h5 : t5.regs.get? .x19 = some x19 := by
    rw [k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known19
  obtain ⟨t6,r5,l6,slot5,k5⟩ := l5.slotStore (b:=6) (x:=x19) e f sp5
    (.Regidx 19) 32 32 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg19 _ _ ((prepare_read (by decide)).trans h5)) rfl
  have sp6 := (k5 .x2 (by decide)).trans sp5
  have same6 := slot5.same e same5
  obtain ⟨x20,known20⟩ := e.saved .x20 (by decide)
  have h6 : t6.regs.get? .x20 = some x20 := by
    rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known20
  obtain ⟨t7,r6,l7,slot6,k6⟩ := l6.slotStore (b:=7) (x:=x20) e f sp6
    (.Regidx 20) 40 40 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg20 _ _ ((prepare_read (by decide)).trans h6)) rfl
  have sp7 := (k6 .x2 (by decide)).trans sp6
  have same7 := slot6.same e same6
  obtain ⟨x21,known21⟩ := e.saved .x21 (by decide)
  have h7 : t7.regs.get? .x21 = some x21 := by
    rw [k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known21
  obtain ⟨t8,r7,l8,slot7,k7⟩ := l7.slotStore (b:=8) (x:=x21) e f sp7
    (.Regidx 21) 48 48 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg21 _ _ ((prepare_read (by decide)).trans h7)) rfl
  have sp8 := (k7 .x2 (by decide)).trans sp7
  have same8 := slot7.same e same7
  obtain ⟨x22,known22⟩ := e.saved .x22 (by decide)
  have h8 : t8.regs.get? .x22 = some x22 := by
    rw [k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known22
  obtain ⟨t9,r8,l9,slot8,k8⟩ := l8.slotStore (b:=9) (x:=x22) e f sp8
    (.Regidx 22) 56 56 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans h8)) rfl
  have sp9 := (k8 .x2 (by decide)).trans sp8
  have same9 := slot8.same e same8
  obtain ⟨x23,known23⟩ := e.saved .x23 (by decide)
  have h9 : t9.regs.get? .x23 = some x23 := by
    rw [k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known23
  obtain ⟨t10,r9,l10,slot9,k9⟩ := l9.slotStore (b:=10) (x:=x23) e f sp9
    (.Regidx 23) 64 64 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans h9)) rfl
  have sp10 := (k9 .x2 (by decide)).trans sp9
  have same10 := slot9.same e same9
  obtain ⟨x24,known24⟩ := e.saved .x24 (by decide)
  have h10 : t10.regs.get? .x24 = some x24 := by
    rw [k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known24
  obtain ⟨t11,r10,l11,slot10,k10⟩ := l10.slotStore (b:=11) (x:=x24) e f sp10
    (.Regidx 24) 72 72 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg24 _ _ ((prepare_read (by decide)).trans h10)) rfl
  have sp11 := (k10 .x2 (by decide)).trans sp10
  have same11 := slot10.same e same10
  obtain ⟨x25,known25⟩ := e.saved .x25 (by decide)
  have h11 : t11.regs.get? .x25 = some x25 := by
    rw [k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known25
  obtain ⟨t12,r11,l12,slot11,k11⟩ := l11.slotStore (b:=12) (x:=x25) e f sp11
    (.Regidx 25) 80 80 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans h11)) rfl
  have sp12 := (k11 .x2 (by decide)).trans sp11
  have same12 := slot11.same e same11
  obtain ⟨x26,known26⟩ := e.saved .x26 (by decide)
  have h12 : t12.regs.get? .x26 = some x26 := by
    rw [k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known26
  obtain ⟨t13,r12,l13,slot12,k12⟩ := l12.slotStore (b:=13) (x:=x26) e f sp12
    (.Regidx 26) 88 88 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg26 _ _ ((prepare_read (by decide)).trans h12)) rfl
  have sp13 := (k12 .x2 (by decide)).trans sp12
  have same13 := slot12.same e same12
  obtain ⟨x27,known27⟩ := e.saved .x27 (by decide)
  have h13 : t13.regs.get? .x27 = some x27 := by
    rw [k12 _ (by decide), k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact known27
  obtain ⟨t14,r13,l14,slot13,k13⟩ := l13.slotStore (b:=14) (x:=x27) e f sp13
    (.Regidx 27) 96 96 (by decide) (by decide) rfl rfl
    (YamuxEmit.RISCV64.reg27 _ _ ((prepare_read (by decide)).trans h13)) rfl
  have sp14 := (k13 .x2 (by decide)).trans sp13
  have same14 := slot13.same e same13
  refine ⟨t14,(((((((((((((r0.append r1).append r2).append r3).append r4).append r5).append r6).append r7).append r8).append r9).append r10).append r11).append r12).append r13),l14,⟨same14,?_,sp14⟩,?_,?_,?_,?_⟩
  · constructor
    · rw [slot13.other e (j:=0) (by decide) (by decide) (by decide),
          slot12.other e (j:=0) (by decide) (by decide) (by decide),
          slot11.other e (j:=0) (by decide) (by decide) (by decide),
          slot10.other e (j:=0) (by decide) (by decide) (by decide),
          slot9.other e (j:=0) (by decide) (by decide) (by decide),
          slot8.other e (j:=0) (by decide) (by decide) (by decide),
          slot7.other e (j:=0) (by decide) (by decide) (by decide),
          slot6.other e (j:=0) (by decide) (by decide) (by decide),
          slot5.other e (j:=0) (by decide) (by decide) (by decide),
          slot4.other e (j:=0) (by decide) (by decide) (by decide),
          slot3.other e (j:=0) (by decide) (by decide) (by decide),
          slot2.other e (j:=0) (by decide) (by decide) (by decide),
          slot1.here e]
    · rw [slot13.other e (j:=8) (by decide) (by decide) (by decide),
          slot12.other e (j:=8) (by decide) (by decide) (by decide),
          slot11.other e (j:=8) (by decide) (by decide) (by decide),
          slot10.other e (j:=8) (by decide) (by decide) (by decide),
          slot9.other e (j:=8) (by decide) (by decide) (by decide),
          slot8.other e (j:=8) (by decide) (by decide) (by decide),
          slot7.other e (j:=8) (by decide) (by decide) (by decide),
          slot6.other e (j:=8) (by decide) (by decide) (by decide),
          slot5.other e (j:=8) (by decide) (by decide) (by decide),
          slot4.other e (j:=8) (by decide) (by decide) (by decide),
          slot3.other e (j:=8) (by decide) (by decide) (by decide),
          slot2.here e,
          known8]
    · rw [slot13.other e (j:=16) (by decide) (by decide) (by decide),
          slot12.other e (j:=16) (by decide) (by decide) (by decide),
          slot11.other e (j:=16) (by decide) (by decide) (by decide),
          slot10.other e (j:=16) (by decide) (by decide) (by decide),
          slot9.other e (j:=16) (by decide) (by decide) (by decide),
          slot8.other e (j:=16) (by decide) (by decide) (by decide),
          slot7.other e (j:=16) (by decide) (by decide) (by decide),
          slot6.other e (j:=16) (by decide) (by decide) (by decide),
          slot5.other e (j:=16) (by decide) (by decide) (by decide),
          slot4.other e (j:=16) (by decide) (by decide) (by decide),
          slot3.here e,
          known9]
    · rw [slot13.other e (j:=24) (by decide) (by decide) (by decide),
          slot12.other e (j:=24) (by decide) (by decide) (by decide),
          slot11.other e (j:=24) (by decide) (by decide) (by decide),
          slot10.other e (j:=24) (by decide) (by decide) (by decide),
          slot9.other e (j:=24) (by decide) (by decide) (by decide),
          slot8.other e (j:=24) (by decide) (by decide) (by decide),
          slot7.other e (j:=24) (by decide) (by decide) (by decide),
          slot6.other e (j:=24) (by decide) (by decide) (by decide),
          slot5.other e (j:=24) (by decide) (by decide) (by decide),
          slot4.here e,
          known18]
    · rw [slot13.other e (j:=32) (by decide) (by decide) (by decide),
          slot12.other e (j:=32) (by decide) (by decide) (by decide),
          slot11.other e (j:=32) (by decide) (by decide) (by decide),
          slot10.other e (j:=32) (by decide) (by decide) (by decide),
          slot9.other e (j:=32) (by decide) (by decide) (by decide),
          slot8.other e (j:=32) (by decide) (by decide) (by decide),
          slot7.other e (j:=32) (by decide) (by decide) (by decide),
          slot6.other e (j:=32) (by decide) (by decide) (by decide),
          slot5.here e,
          known19]
    · rw [slot13.other e (j:=40) (by decide) (by decide) (by decide),
          slot12.other e (j:=40) (by decide) (by decide) (by decide),
          slot11.other e (j:=40) (by decide) (by decide) (by decide),
          slot10.other e (j:=40) (by decide) (by decide) (by decide),
          slot9.other e (j:=40) (by decide) (by decide) (by decide),
          slot8.other e (j:=40) (by decide) (by decide) (by decide),
          slot7.other e (j:=40) (by decide) (by decide) (by decide),
          slot6.here e,
          known20]
    · rw [slot13.other e (j:=48) (by decide) (by decide) (by decide),
          slot12.other e (j:=48) (by decide) (by decide) (by decide),
          slot11.other e (j:=48) (by decide) (by decide) (by decide),
          slot10.other e (j:=48) (by decide) (by decide) (by decide),
          slot9.other e (j:=48) (by decide) (by decide) (by decide),
          slot8.other e (j:=48) (by decide) (by decide) (by decide),
          slot7.here e,
          known21]
    · rw [slot13.other e (j:=56) (by decide) (by decide) (by decide),
          slot12.other e (j:=56) (by decide) (by decide) (by decide),
          slot11.other e (j:=56) (by decide) (by decide) (by decide),
          slot10.other e (j:=56) (by decide) (by decide) (by decide),
          slot9.other e (j:=56) (by decide) (by decide) (by decide),
          slot8.here e,
          known22]
    · rw [slot13.other e (j:=64) (by decide) (by decide) (by decide),
          slot12.other e (j:=64) (by decide) (by decide) (by decide),
          slot11.other e (j:=64) (by decide) (by decide) (by decide),
          slot10.other e (j:=64) (by decide) (by decide) (by decide),
          slot9.here e,
          known23]
    · rw [slot13.other e (j:=72) (by decide) (by decide) (by decide),
          slot12.other e (j:=72) (by decide) (by decide) (by decide),
          slot11.other e (j:=72) (by decide) (by decide) (by decide),
          slot10.here e,
          known24]
    · rw [slot13.other e (j:=80) (by decide) (by decide) (by decide),
          slot12.other e (j:=80) (by decide) (by decide) (by decide),
          slot11.here e,
          known25]
    · rw [slot13.other e (j:=88) (by decide) (by decide) (by decide),
          slot12.here e,
          known26]
    · rw [slot13.here e,
          known27]
  · rw [k13 _ (by decide), k12 _ (by decide), k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact e.state
  · rw [k13 _ (by decide), k12 _ (by decide), k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact e.peer
  · rw [k13 _ (by decide), k12 _ (by decide), k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact e.now
  · rw [k13 _ (by decide), k12 _ (by decide), k11 _ (by decide), k10 _ (by decide), k9 _ (by decide), k8 _ (by decide), k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), k0.gpr _ (by decide) (by decide)]
    exact e.output

end Libp2p.PeerScore.RISCV64
