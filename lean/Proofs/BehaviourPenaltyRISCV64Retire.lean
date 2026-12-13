import Proofs.BehaviourPenaltyRISCV64Decode
import Proofs.BehaviourPenaltyRISCV64Fetch
import Proofs.RISCV64FFlags
import Proofs.VarintGetRISCV64Steps
import Proofs.RoomRISCV64Steps
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinuxRAM (put read_put)
open Libp2p.VarintGet.RISCV64 (run_bind run_pure run_read run_tick)

set_option maxRecDepth 100000

theorem retire_effect {before after : Machine} (width : Nat) (inst : instruction)
    (current target : BitVec 64) (pc : before.regs.get? .PC = some current)
    (effect : (executeLeaf inst).run
      (put before .nextPC (current + BitVec.ofNat 64 width)) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some target) :
    (retireDecoded width inst).run before = .ok true (put after .PC target) := by
  have readPC : (get_arch_pc ()).run before = .ok current before := run_read before .PC current pc
  have npc (address : BitVec 64) :
      (set_next_pc address).run before = .ok () (put before .nextPC address) := rfl
  simp only [retireDecoded, run_bind, readPC, npc, effect, run_tick _ _ next, run_pure]

theorem execute_ori (s after : Machine) (src dst : regidx) (imm : BitVec 12) (x : BitVec 64)
    (a : (rX_bits src).run s = .ok x s)
    (write : (wX_bits dst (x ||| sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ORI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, a, write, run_pure, RETIRE_SUCCESS]

theorem execute_srl (s after : Machine) (rs₂ rs₁ dst : regidx) (x y : BitVec 64)
    (a : (rX_bits rs₁).run s = .ok x s) (b : (rX_bits rs₂).run s = .ok y s)
    (write : (wX_bits dst (x >>> (y.toNat % 64))).run s = .ok () after) :
    (execute_RTYPE rs₂ rs₁ dst .SRL).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, a, b, RETIRE_SUCCESS]
  have shift : Sail.shift_bits_right x
      (Sail.BitVec.extractLsb y ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0) =
        x >>> (y.toNat % 64) := by
    change x >>> (y.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [run_pure]
  rw [shift, write]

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

set_option linter.unusedSimpArgs false in
theorem execute_blt (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (readX : (rX_bits left).run s = .ok x s) (readY : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BLT).run s =
      .ok (.Retire_Success ()) (if x.toInt < y.toInt then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x.toInt < y.toInt <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, readX, readY,
      RETIRE_SUCCESS, take, destination, branch, zopz0zI_s, BitVec.slt]

theorem actual_fflags (s : Machine) (mask : BitVec 64) (control : BitVec 32) (isa status : BitVec 64)
    (defined : s.regs.get? .fcsr = some control)
    (mstatus : s.regs.get? .mstatus = some status)
    (privilege : s.regs.get? .cur_privilege = some .User)
    (misa : s.regs.get? .misa = some isa)
    (extension : _get_Misa_F isa = 1#1)
    (enabled : _get_Mstatus_FS status ≠ 0#2)
    (zfinx : (currentlyEnabled .Ext_Zfinx).run s = .ok false s)
    (source : (rX_bits (.Regidx 12)).run s = .ok mask s) :
    (executeLeaf (.CSRReg (1, .Regidx 12, .Regidx 0, .CSRRS))).run s =
      .ok (.Retire_Success ()) (Libp2p.RISCV64.FFlags.withFflags s control status
        (_get_Fcsr_FFLAGS control ||| mask.setWidth 5)) := by
  change (Libp2p.RISCV64.FFlags.csrSetFFlags (.Regidx 12)).run s = _
  apply Libp2p.RISCV64.FFlags.setStickyFFlags _ _ _ rfl source .User privilege _ _ _ defined mstatus
  exact Libp2p.RISCV64.FFlags.allowUserFFlags s isa status misa mstatus extension enabled zfinx

end Libp2p.BehaviourPenalty.RISCV64
