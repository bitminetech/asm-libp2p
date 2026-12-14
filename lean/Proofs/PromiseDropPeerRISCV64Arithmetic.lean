import Proofs.PromiseDropPeerRISCV64Control

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem arithAt2 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 2))
    (src : t.regs.get? .x11 = some (BitVec.ofNat 64 c.offset))
    (state : t.regs.get? .x10 = some c.stateBase) :
    ∃ u, ClosedStep c p t u (event c 2) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 3) ∧ u.mem = t.mem ∧
      u.regs.get? .x11 = some (c.table) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x11 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 2 t
  have arg := read11 m _ ((prepareRead (by decide)).trans src)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 2).scalar).run m =
      .ok (.Retire_Success ()) (put m .x11 (c.table)) := by
    have other := read10 m _ ((prepareRead (by decide)).trans state)
    refine ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 10) (.Regidx 11) _ _ _ arg other ?_
    rw [BitVec.add_comm]
    rfl
  exact ⟨advanceRegister c.base 2 t .x11 (c.table),
    e.closedWriteRegister stable loaded 2 pc .x11 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 2 3 t .x11 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt3 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 3)) :
    ∃ u, ClosedStep c p t u (event c 3) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 4) ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some (BitVec.ofNat 64 capacity) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 3 t
  have sem : (QEvent.RISCV64.executeScalar (siteAt 3).scalar).run m =
      .ok (.Retire_Success ()) (put m .x10 (BitVec.ofNat 64 capacity)) := by
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 1024 (0) rfl ?_
    rfl
  exact ⟨advanceRegister c.base 3 t .x10 (BitVec.ofNat 64 capacity),
    e.closedWriteRegister stable loaded 3 pc .x10 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 3 4 t .x10 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt4 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 4)) :
    ∃ u, ClosedStep c p t u (event c 4) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 5) ∧ u.mem = t.mem ∧
      u.regs.get? .x13 = some (vacant) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x13 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 4 t
  have sem : (QEvent.RISCV64.executeScalar (siteAt 4).scalar).run m =
      .ok (.Retire_Success ()) (put m .x13 (vacant)) := by
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 13) (-1) (0) rfl ?_
    rfl
  exact ⟨advanceRegister c.base 4 t .x13 (vacant),
    e.closedWriteRegister stable loaded 4 pc .x13 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 4 5 t .x13 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt8 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 8)) {a : Address}
    (src : t.regs.get? .x11 = some (a)) :
    ∃ u, ClosedStep c p t u (event c 8) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 9) ∧ u.mem = t.mem ∧
      u.regs.get? .x11 = some (a + 56) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x11 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 8 t
  have arg := read11 m _ ((prepareRead (by decide)).trans src)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 8).scalar).run m =
      .ok (.Retire_Success ()) (put m .x11 (a + 56)) := by
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) 56 (a) arg ?_
    rfl
  exact ⟨advanceRegister c.base 8 t .x11 (a + 56),
    e.closedWriteRegister stable loaded 8 pc .x11 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 8 9 t .x11 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem arithAt9 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 9)) {n : Nat}
    (src : t.regs.get? .x10 = some (BitVec.ofNat 64 (n+1))) :
    ∃ u, ClosedStep c p t u (event c 9) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 10) ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some (BitVec.ofNat 64 n) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base 9 t
  have arg := read10 m _ ((prepareRead (by decide)).trans src)
  have sem : (QEvent.RISCV64.executeScalar (siteAt 9).scalar).run m =
      .ok (.Retire_Success ()) (put m .x10 (BitVec.ofNat 64 n)) := by
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 10) (-1) (BitVec.ofNat 64 (n+1)) arg ?_
    have dec : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
      change BitVec.ofNat 64 n + 0#64 = _
      rw [BitVec.add_zero]
    rw [dec]
    rfl
  exact ⟨advanceRegister c.base 9 t .x10 (BitVec.ofNat 64 n),
    e.closedWriteRegister stable loaded 9 pc .x10 _ (by decide) sem,
    advance_stable stable _ _ _ _ rfl, loaded.memory rfl,
    advancePc c.base 9 10 t .x10 _ rfl, rfl, advanceKnown _ _ _ _ _ (by decide),
    fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

end Libp2p.PromiseDropPeer.RISCV64
