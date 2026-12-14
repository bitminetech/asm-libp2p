import Proofs.AppStreamRISCV64Control

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open ShellSize.RISCV64 (execute_add execute_addi execute_andi)

theorem op10 (b : Boundary c p s) (a : Active c p s t 10)
    (ptr : t.regs.get? .x5 = some c.node)
    (slot : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s))) :
    let u := advanceRegister c.base 10 t .x5 (c.node + BitVec.ofNat 64 (c.live p s))
    ClosedStep c p (c.live p s) 10 t u ∧ Active c p s u 11 := by
  refine ⟨b.closeRegister a.stable a.loaded 10 a.pc .x5 _ rfl ?_,
    a.register .x5 _ rfl (by decide) rfl⟩
  intro m eq _ ready
  apply ready.write_register _ _ (by decide)
  exact execute_add _ (r 5) (r 7) (r 5) c.node (BitVec.ofNat 64 (c.live p s)) _
    (read_x5 _ _ (by rw [prepare_read (by decide), eq]; exact ptr))
    (read_x7 _ _ (by rw [prepare_read (by decide), eq]; exact slot)) (write_x5 _ _)

theorem op12 (b : Boundary c p s) (a : Active c p s t 12) :
    let u := advanceRegister c.base 12 t .x29 (applicationKind)
    ClosedStep c p (c.live p s) 12 t u ∧ Active c p s u 13 := by
  refine ⟨b.closeRegister a.stable a.loaded 12 a.pc .x29 _ rfl ?_,
    a.register .x29 _ rfl (by decide) rfl⟩
  intro m eq _ ready
  apply ready.write_register _ _ (by decide)
  exact execute_addi _ _ (r 0) (r 29) 3 0 (readZero _) rfl

theorem op15 (b : Boundary c p s) (a : Active c p s t 15)
    (flags : Address) (known : t.regs.get? .x28 = some flags) :
    let u := advanceRegister c.base 15 t .x28 (flags &&& 128#64)
    ClosedStep c p (c.live p s) 15 t u ∧ Active c p s u 16 := by
  refine ⟨b.closeRegister a.stable a.loaded 15 a.pc .x28 _ rfl ?_,
    a.register .x28 _ rfl (by decide) rfl⟩
  intro m eq _ ready
  apply ready.write_register _ _ (by decide)
  exact execute_andi _ _ (r 28) (r 28) 128 flags
    (read_x28 _ _ (by rw [prepare_read (by decide), eq]; exact known)) rfl

theorem op17 (b : Boundary c p s) (a : Active c p s t 17) :
    let u := advanceRegister c.base 17 t .x7 (0#64)
    ClosedStep c p (c.live p s) 17 t u ∧ Active c p s u 18 := by
  refine ⟨b.closeRegister a.stable a.loaded 17 a.pc .x7 _ rfl ?_,
    a.register .x7 _ rfl (by decide) rfl⟩
  intro m eq _ ready
  apply ready.write_register _ _ (by decide)
  exact execute_addi _ _ (r 0) (r 7) 0 0 (readZero _) rfl

theorem op19 (b : Boundary c p s) (a : Active c p s t 19) :
    let u := advanceRegister c.base 19 t .x10 (0#64)
    ClosedStep c p (c.live p s) 19 t u ∧ Active c p s u 20 := by
  refine ⟨b.closeRegister a.stable a.loaded 19 a.pc .x10 _ rfl ?_,
    a.register .x10 _ rfl (by decide) rfl⟩
  intro m eq _ ready
  apply ready.write_register _ _ (by decide)
  exact execute_addi _ _ (r 0) (r 10) 0 0 (readZero _) rfl

omit placement inner in
theorem flagged (x : Address) : (x &&& 128#64) ≠ 0#64 ↔ reported x = true := by
  constructor
  · intro h
    false_or_by_contra
    rename_i missing
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases bit : i = 7
    · subst i
      simp [reported] at missing
      simp [missing]
    · have notSet : (128#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (128 : Nat).testBit i = false
        rw [show (128 : Nat) = 2^7 by decide, Nat.testBit_two_pow]
        simp [Ne.symm bit]
      simp [notSet]
  · intro marked eq
    have h := congrArg (fun v : Address => v.getLsbD 7) eq
    change (x &&& 128#64).getLsbD 7 = false at h
    rw [BitVec.getLsbD_and, show x.getLsbD 7 = true from marked] at h
    contradiction

end Libp2p.AppStream.RISCV64
