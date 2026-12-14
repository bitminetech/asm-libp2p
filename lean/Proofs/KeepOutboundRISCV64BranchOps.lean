import Proofs.KeepOutboundRISCV64Memory

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}

set_option linter.unusedSimpArgs false in
theorem execute_beq (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s) (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BEQ).run s =
      .ok (.Retire_Success ()) (if x = y then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x = y <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, destination, branch]

set_option linter.unusedSimpArgs false in
theorem execute_bne (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s) (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BNE).run s =
      .ok (.Retire_Success ()) (if x ≠ y then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x = y <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, destination, branch]

set_option linter.unusedSimpArgs false in
theorem execute_bgeu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s) (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BGEU).run s =
      .ok (.Retire_Success ()) (if y.toNat ≤ x.toNat then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : y.toNat ≤ x.toNat
  · have notLt : ¬x.toNat < y.toNat := by omega
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, notLt, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ule]
  · have lt : x.toNat < y.toNat := by omega
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, lt, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ule]

set_option linter.unusedSimpArgs false in
theorem execute_bltu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s)
    (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BLTU).run s =
      .ok (.Retire_Success ()) (if x.toNat < y.toNat then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x.toNat < y.toNat <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, destination, branch, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem execute_unlinked_jump (s : Machine) (pc next : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump := permit_jump s _ aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, jump]
  rfl

end Libp2p.KeepOutbound.RISCV64
