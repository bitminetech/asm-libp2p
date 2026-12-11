import Proofs.ZeroRISCV64Memory

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (executeScalar)
open Discv5.RISCV64.LinuxRAM (put run_bind run_pure run_read permit_jump)

set_option linter.unusedSimpArgs false in
private theorem execute_beq (s : Machine) (pc x y : BitVec 64) (left right : regidx)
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
private theorem execute_bne (s : Machine) (pc x y : BitVec 64) (left right : regidx)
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
private theorem execute_bltu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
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

inductive Branch : Index → BitVec 13 → regidx → regidx → Index →
    (BitVec 64 → BitVec 64 → Prop) → Prop where
  | offset : Branch 2 60 (.Regidx 5) (.Regidx 6) 22 (fun x y => x.toNat < y.toNat)
  | count : Branch 5 48 (.Regidx 5) (.Regidx 7) 22 (fun x y => x.toNat < y.toNat)
  | unaligned : Branch 8 20 (.Regidx 6) (.Regidx 0) 15 Ne
  | wordExit : Branch 10 14 (.Regidx 7) (.Regidx 5) 15 (fun x y => x.toNat < y.toNat)
  | byteExit : Branch 15 14 (.Regidx 7) (.Regidx 0) 20 Eq

theorem branchDestination {i target : Index} {base : BitVec 64} {disp : BitVec 13}
    {left right : regidx} {pred : BitVec 64 → BitVec 64 → Prop}
    (which : Branch i disp left right target pred) :
    sitePC base i + sign_extend (m := 64) disp = sitePC base target := by
  cases which <;> simp only [sitePC, BitVec.add_assoc] <;> rfl

set_option maxHeartbeats 1200000 in
theorem branchEffect {i target : Index} {disp : BitVec 13} {left right : regidx}
    {pred : BitVec 64 → BitVec 64 → Prop} (which : Branch i disp left right target pred)
    {s : Machine} {base x y : BitVec 64} [Decidable (pred x y)]
    (pc : s.regs.get? .PC = some (sitePC base i))
    (readLeft : (rX_bits left).run s = .ok x s) (readRight : (rX_bits right).run s = .ok y s)
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ())
      (if pred x y then put s .nextPC (sitePC base target) else s) := by
  have dest := branchDestination (base := base) which
  cases which
  · by_cases taken : x.toNat < y.toNat
    · simpa only [if_pos taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x.toNat < y.toNat
    · simpa only [if_pos taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x ≠ y
    · simpa only [if_pos taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x.toNat < y.toNat
    · simpa only [if_pos taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x = y
    · simpa only [if_pos taken] using execute_beq s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_beq s _ x y _ _ _ _ pc readLeft readRight dest even compressed

end Libp2p.Zero.RISCV64
