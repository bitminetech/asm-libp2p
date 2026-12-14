import Proofs.GossipInReadyRISCV64FrameSteps

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

theorem arithAt4 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 4))
    (x : t.regs.get? .x2 = some (c.frameBase)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 4) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 5) ∧
      u.mem = t.mem ∧ u.regs.get? .x12 = some (c.slot 3) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x12 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 4 t
  have arg := read2 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 4).scalar).run m =
      .ok (.Retire_Success ()) (put m .x12 (c.slot 3)) := by
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 24 _ arg rfl
  exact ⟨advanceRegister c.base 4 t .x12 (c.slot 3),
    e.closedWriteRegister stable loaded 4 pc .x12 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 4 5 t .x12 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt12 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 12))
    (x : t.regs.get? .x2 = some (c.frameBase)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 12) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 13) ∧
      u.mem = t.mem ∧ u.regs.get? .x11 = some (c.slot 4) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x11 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 12 t
  have arg := read2 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 12).scalar).run m =
      .ok (.Retire_Success ()) (put m .x11 (c.slot 4)) := by
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 32 _ arg rfl
  exact ⟨advanceRegister c.base 12 t .x11 (c.slot 4),
    e.closedWriteRegister stable loaded 12 pc .x11 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 12 13 t .x11 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt13 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 13))
    (x : t.regs.get? .x2 = some (c.frameBase)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 13) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 14) ∧
      u.mem = t.mem ∧ u.regs.get? .x12 = some (c.slot 5) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x12 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 13 t
  have arg := read2 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 13).scalar).run m =
      .ok (.Retire_Success ()) (put m .x12 (c.slot 5)) := by
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 40 _ arg rfl
  exact ⟨advanceRegister c.base 13 t .x12 (c.slot 5),
    e.closedWriteRegister stable loaded 13 pc .x12 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 13 14 t .x12 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt9 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 9))
    (x : t.regs.get? .x5 = some (c.request.streamOffset))
    (y : t.regs.get? .x10 = some (c.request.state)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 9) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 10) ∧
      u.mem = t.mem ∧ u.regs.get? .x5 = some (streamPtr c) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 9 t
  have arg := read5 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 9).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (streamPtr c)) := by
    have other := read10 m _ ((prepareRead (by decide)).trans y)
    refine ShellSize.RISCV64.execute_add m (.Regidx 5) (.Regidx 10) (.Regidx 5) _ _ _ arg other ?_
    rw [BitVec.add_comm]
    rfl
  exact ⟨advanceRegister c.base 9 t .x5 (streamPtr c),
    e.closedWriteRegister stable loaded 9 pc .x5 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 9 10 t .x5 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt17 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 17))
    (x : t.regs.get? .x5 = some (BitVec.ofNat 64 c.request.peerOffset))
    (y : t.regs.get? .x6 = some (c.request.state)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 17) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 18) ∧
      u.mem = t.mem ∧ u.regs.get? .x5 = some (peerPtr c) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 17 t
  have arg := read5 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 17).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (peerPtr c)) := by
    have other := read6 m _ ((prepareRead (by decide)).trans y)
    refine ShellSize.RISCV64.execute_add m (.Regidx 5) (.Regidx 6) (.Regidx 5) _ _ _ arg other ?_
    rw [BitVec.add_comm]
    rfl
  exact ⟨advanceRegister c.base 17 t .x5 (peerPtr c),
    e.closedWriteRegister stable loaded 17 pc .x5 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 17 18 t .x5 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt21 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 21))
    (x : t.regs.get? .x6 = some (c.request.read c.request.flagsAddress)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 21) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 22) ∧
      u.mem = t.mem ∧ u.regs.get? .x6 = some (resetNegotiation (c.request.read c.request.flagsAddress)) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 21 t
  have arg := read6 m _ ((prepareRead (by decide)).trans x)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 21).scalar).run m =
      .ok (.Retire_Success ()) (put m .x6 (resetNegotiation (c.request.read c.request.flagsAddress))) := by
    exact ShellSize.RISCV64.execute_andi m _ (.Regidx 6) (.Regidx 6) (-113) _ arg rfl
  exact ⟨advanceRegister c.base 21 t .x6 (resetNegotiation (c.request.read c.request.flagsAddress)),
    e.closedWriteRegister stable loaded 21 pc .x6 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 21 22 t .x6 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

end Libp2p.GossipInReady.RISCV64
