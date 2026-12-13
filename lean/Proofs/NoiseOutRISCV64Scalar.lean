import Proofs.NoiseOutRISCV64Fetch
import Proofs.VarintLengthRISCV64
import Proofs.NoiseOutRISCV64Support

namespace Libp2p.NoiseOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

theorem execute_nonzero (s : Machine) (pc value : Address) (disp : BitVec 13)
    (target : Address)
    (atPC : s.regs.get? .PC = some pc)
    (read : (rX_bits (.Regidx 15#5)).run s = .ok value s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp (.Regidx 0) (.Regidx 15) .BNE).run s =
      .ok (.Retire_Success ()) (if value = 0 then s else put s .nextPC target) := by
  have jump := permit_jump s target aligned compressed
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok (0#64) s := rfl
  by_cases take : value = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero,
      RETIRE_SUCCESS, take, destination, jump]

end Libp2p.NoiseOut.RISCV64
