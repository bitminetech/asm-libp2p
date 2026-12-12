import Proofs.QResetRISCV64Setup

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 read_x10 read_x11 write_x5 write_x11)
open VarintLength.RISCV64 (patchWord)
open MplexHeader.RISCV64 (mapped_equal)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

omit placement in
theorem read_x0 (s : Machine) : (rX_bits (r 0)).run s = .ok 0 s := rfl

theorem input_after_link {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    mappedBytes (p.view (patchWord s (p.physical (c.slot 40)) c.returnPC)) c.input 8 =
      c.request.stream := by
  have allowed : c.writable (c.slot 40) := .inl ⟨5, rfl⟩
  rw [← b.streamWord]
  apply mapped_equal
  intro i hi
  unfold Discv5.RISCV64.LinuxRAM.Placement.view
  change ((patchWord s (p.physical (c.slot 40)) c.returnPC).mem[
      (p.physical (c.input + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (s.mem[(p.physical (c.input + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj hit
  apply b.frameInput (c.slot 40 + BitVec.ofNat 64 j) (slotSpan b.frameValid 40 (by decide) j hj)
    (c.input + BitVec.ofNat 64 i)
    (VarintLength.RISCV64.region_contains_offset _ b.inputValid _ hi)
  exact (b.contiguous _ allowed _ hj).trans hit.symm

theorem setup_before_call {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    ∃ u, Prefix c p [0,1,2,3,4,5,6,7,8,9,10] s u ∧ Active c p s u 11 ∧
      u.regs.get? .x10 = some c.events ∧ u.regs.get? .x11 = some c.frameBase ∧
      u.regs.get? .x12 = some (c.slot 16) ∧ u.mem = (stackWrites c p s).mem := by
  let t0 := s
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨ran0, a1⟩ := initial b ⟨b.wrapper, b.callee⟩
  have ret1 : t1.regs.get? .x1 = some c.returnPC := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b.link
  have arg1 : t1.regs.get? .x11 = some c.input := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b.streamArg
  have queue1 : t1.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b.stateArg
  let t2 := storeAdvanced p c.base 1 t1 (c.slot 40) c.returnPC
  obtain ⟨ran1, a2⟩ := a1.write b 40 (r 1) 40 c.returnPC rfl
    (fun m regs => read_x1 m _ (by rw [regs, prepare_read (by decide)]; exact ret1))
    (by rfl) ⟨5, rfl⟩ (by decide)
    (by simp only [observed, wrapperEvent, Option.map_some, show (1 : Fin 21).val = 1 from rfl, a1.stack] <;> rfl)
    (j := 2) rfl
  have arg2 : t2.regs.get? .x11 = some c.input := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans arg1
  have queue2 : t2.regs.get? .x10 = some c.events := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans queue1
  have savedInput : mappedBytes (p.view t2) c.input 8 = c.request.stream := input_after_link (s := s) b
  let t3 := advanceRegister c.base 2 t2 .x5 c.request.stream
  obtain ⟨ran2, a3⟩ := a2.load b (r 11) (r 5) .x5 id 0 c.input c.input c.request.stream rfl
    (fun m regs => read_x11 m _ (by rw [regs, prepare_read (by decide)]; exact arg2))
    (.inr (.inl rfl)) (BitVec.add_zero _) b.inputAligned savedInput
    ⟨c.arg, by simp [Call.regions], fun i hi => VarintLength.RISCV64.region_contains_offset _ b.inputValid _ hi⟩
    write_x5 (by decide) (by decide) rfl
    (by
      change (⟨_, _, (t2.regs.get? .x11).map (fun p => (false, p, 8))⟩ : QEvent.RISCV64.Observation) = _
      rw [arg2]
      rfl)
    (j := 3) rfl
  have stream3 : t3.regs.get? .x5 = some c.request.stream := advance_known _ _ _ _ _ (by decide)
  have queue3 : t3.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queue2
  let t4 := storeAdvanced p c.base 3 t3 (c.slot 24) c.events
  obtain ⟨ran3, a4⟩ := a3.write b 24 (r 10) 24 c.events rfl
    (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact queue3))
    (by rfl) ⟨3, rfl⟩ (by decide)
    (by simp only [observed, wrapperEvent, Option.map_some, show (3 : Fin 21).val = 3 from rfl, a3.stack] <;> rfl)
    (j := 4) rfl
  have stream4 : t4.regs.get? .x5 = some c.request.stream := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans stream3
  have queue4 : t4.regs.get? .x10 = some c.events := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans queue3
  let t5 := storeAdvanced p c.base 4 t4 (c.slot 32) c.request.stream
  obtain ⟨ran4, a5⟩ := a4.write b 32 (r 5) 32 c.request.stream rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact stream4))
    (by rfl) ⟨4, rfl⟩ (by decide)
    (by simp only [observed, wrapperEvent, Option.map_some, show (4 : Fin 21).val = 4 from rfl, a4.stack] <;> rfl)
    (j := 5) rfl
  have queue5 : t5.regs.get? .x10 = some c.events := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans queue4
  let t6 := advanceRegister c.base 5 t5 .x5 6
  have ran5 := b.closeRegister a5.stable a5.loaded 5 a5.pc .x5 6 rfl
    (fun _ _ _ ready => by
      apply ready.write_register .x5 _ (by decide)
      exact ShellSize.RISCV64.execute_addi _ _ (r 0) (r 5) 6 0 (read_x0 _) (write_x5 _ 6))
  have a6 := a5.register .x5 6 rfl (by decide) (j := 6) rfl
  have word6 : t6.regs.get? .x5 = some 6 := advance_known _ _ _ _ _ (by decide)
  have queue6 : t6.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queue5
  let t7 := storeAdvanced p c.base 6 t6 (c.slot 0) 6
  obtain ⟨ran6, a7⟩ := a6.write b 0 (r 5) 0 6 rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact word6))
    (by simp [Call.slot]) ⟨0, rfl⟩ (by decide)
    (by
      change (⟨_, _, (t6.regs.get? .x2).map (fun p => (true, p, 8))⟩ : QEvent.RISCV64.Observation) =
        ⟨_, _, some (true, c.slot 0, 8)⟩
      have mapped := congrArg (Option.map (fun p : Address => (true, p, 8))) a6.stack
      have address : c.slot 0 = c.frameBase := BitVec.add_zero _
      rw [address]
      exact congrArg (fun data => (⟨sitePC c.base 6, _, data⟩ : QEvent.RISCV64.Observation)) mapped)
    (j := 7) rfl
  have queue7 : t7.regs.get? .x10 = some c.events := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans queue6
  let t8 := advanceRegister c.base 7 t7 .x5 32
  have ran7 := b.closeRegister a7.stable a7.loaded 7 a7.pc .x5 32 rfl
    (fun _ _ _ ready => by
      apply ready.write_register .x5 _ (by decide)
      exact ShellSize.RISCV64.execute_addi _ _ (r 0) (r 5) 32 0 (read_x0 _) (write_x5 _ 32))
  have a8 := a7.register .x5 32 rfl (by decide) (j := 8) rfl
  have word8 : t8.regs.get? .x5 = some 32 := advance_known _ _ _ _ _ (by decide)
  have queue8 : t8.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queue7
  let t9 := storeAdvanced p c.base 8 t8 (c.slot 8) 32
  obtain ⟨ran8, a9⟩ := a8.write b 8 (r 5) 8 32 rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact word8))
    (by rfl) ⟨1, rfl⟩ (by decide)
    (by simp only [observed, wrapperEvent, Option.map_some, show (8 : Fin 21).val = 8 from rfl, a8.stack] <;> rfl)
    (j := 9) rfl
  have queue9 : t9.regs.get? .x10 = some c.events := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans queue8
  let t10 := advanceRegister c.base 9 t9 .x11 c.frameBase
  have ran9 := b.closeRegister a9.stable a9.loaded 9 a9.pc .x11 c.frameBase rfl
    (fun _ regs _ ready => by
      apply ready.write_register .x11 c.frameBase (by decide)
      exact ShellSize.RISCV64.execute_add _ (r 0) (r 2) (r 11) 0 c.frameBase _
        (read_x0 _) (read_x2 _ _ (by rw [prepare_read (by decide), regs]; exact a9.stack))
        (by
          change (wX_bits (r 11) (0#64 + c.frameBase)).run _ = _
          rw [BitVec.zero_add]
          exact write_x11 _ _))
  have a10 := a9.register .x11 c.frameBase rfl (by decide) (j := 10) rfl
  have arg10 : t10.regs.get? .x11 = some c.frameBase := advance_known _ _ _ _ _ (by decide)
  let t11 := advanceRegister c.base 10 t10 .x12 (c.slot 16)
  have ran10 := b.closeRegister a10.stable a10.loaded 10 a10.pc .x12 (c.slot 16) rfl
    (fun _ regs _ ready => by
      apply ready.write_register .x12 (c.slot 16) (by decide)
      exact ShellSize.RISCV64.execute_addi _ _ (r 2) (r 12) 16 c.frameBase
        (read_x2 _ _ (by rw [prepare_read (by decide), regs]; exact a10.stack)) rfl)
  have a11 := a10.register .x12 (c.slot 16) rfl (by decide) (j := 11) rfl
  have queue10 : t10.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queue9
  have queue11 : t11.regs.get? .x10 = some c.events := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queue10
  have arg11 : t11.regs.get? .x11 = some c.frameBase := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg10
  have out11 : t11.regs.get? .x12 = some (c.slot 16) := advance_known _ _ _ _ _ (by decide)
  exact ⟨t11, .cons ran0 (.cons ran1 (.cons ran2 (.cons ran3 (.cons ran4 (.cons ran5 (.cons ran6 (.cons ran7 (.cons ran8 (.cons ran9 (.cons ran10 (.nil _))))))))))), a11, queue11, arg11, out11, rfl⟩

end Libp2p.QReset.RISCV64
