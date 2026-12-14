import Proofs.FanoutClearTopicRISCV64Locality
import Proofs.ConnHandleRISCV64Registers

namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x10 read_x11)
open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem readX9 (s : Machine) (v : Address) (h : s.regs.get? .x9 = some v) :
    (rX_bits (.Regidx 9)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x9 v h]

theorem readX18 (s : Machine) (v : Address) (h : s.regs.get? .x18 = some v) :
    (rX_bits (.Regidx 18)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x18 v h]

theorem readX19 (s : Machine) (v : Address) (h : s.regs.get? .x19 = some v) :
    (rX_bits (.Regidx 19)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x19 v h]

theorem readX20 (s : Machine) (v : Address) (h : s.regs.get? .x20 = some v) :
    (rX_bits (.Regidx 20)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x20 v h]

theorem prepareRead {base : Address} {i : Fin 39} {s : Machine}
    {reg : Register} (apart : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ apart

theorem advanceRegOther (base : Address) (i : Fin 39) (s : Machine)
    (reg : Register) (value : RegisterType reg) {q : Register}
    (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) (otherReg : q ≠ reg) :
    (advanceRegister base i s reg value).regs.get? q = s.regs.get? q := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ otherPC, read_put_other _ _ _ _ otherReg, prepareRead otherNext]

theorem storeOther (p : Mapping) (base : Address) (i : Fin 39) (s : Machine)
    (a v : Address) {q : Register} (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? q = s.regs.get? q := by
  unfold storeAdvanced
  rw [read_put_other _ _ _ _ otherPC]
  change (prepare base i s).regs.get? q = _
  exact prepareRead otherNext

theorem initialStack {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    let t := advanceRegister c.base 0 s .x2 c.frameBase
    ClosedStep c p s t (wrapperEvent c 0 0) ∧ Stable p s t ∧ Loaded c p t ∧
      t.regs.get? .PC = some (sitePC c.base 1) ∧ t.regs.get? .x2 = some c.frameBase := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have loaded : Loaded c p s := ⟨b.wrapper,b.callee⟩
  have stable := Stable.refl p s
  have sp : c.frameBase = c.stack + (-64#64) := (BitVec.add_neg_eq_sub (x := c.stack) (y := 64#64)).symm
  have old : (prepare c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepareRead (by decide)]
    exact b.stackReg
  have effect : (QEvent.RISCV64.executeScalar (siteAt 0).scalar).run (prepare c.base 0 s) =
      .ok (.Retire_Success ()) (put (prepare c.base 0 s) .x2 c.frameBase) := by
    rw [sp]
    exact MplexHeader.RISCV64.execute_stack_adjust _ c.stack (-64#12) old
  refine ⟨b.closedWriteRegister stable loaded 0 atStart .x2 c.frameBase (by decide) effect,
    advance_stable stable c.base 0 .x2 c.frameBase rfl, loaded.memory rfl, ?_, ?_⟩
  · have follows : sequential c.base 0 = sitePC c.base 1 := by
      change c.base + 0#64 + 2#64 = c.base + 2#64
      simp
    rw [← follows]
    exact read_put _ _ _
  · change (put (put (prepare c.base 0 s) .x2 c.frameBase) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

end Libp2p.FanoutClearTopic.RISCV64
