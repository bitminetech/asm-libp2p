import Proofs.CopyRISCV64Fetch

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM (run_bind run_pure run_read permit_jump)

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
private theorem execute_bgeu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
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
  | destinationOffset : Branch 3 130 (.Regidx 29) (.Regidx 6) 43 (fun x y => x.toNat < y.toNat)
  | destinationCount : Branch 5 122 (.Regidx 29) (.Regidx 5) 43 (fun x y => x.toNat < y.toNat)
  | modeZero : Branch 9 32 (.Regidx 28) (.Regidx 0) 18 Eq
  | wrongMode : Branch 11 104 (.Regidx 28) (.Regidx 30) 45 Ne
  | nonempty : Branch 12 100 (.Regidx 29) (.Regidx 0) 45 Ne
  | ordered : Branch 13 12 (.Regidx 7) (.Regidx 6) 16 (fun x y => y.toNat ≤ x.toNat)
  | overlap : Branch 15 88 (.Regidx 30) (.Regidx 5) 45 (fun x y => x.toNat < y.toNat)
  | sourceOffset : Branch 18 74 (.Regidx 29) (.Regidx 7) 43 (fun x y => x.toNat < y.toNat)
  | sourceCount : Branch 20 66 (.Regidx 29) (.Regidx 5) 43 (fun x y => x.toNat < y.toNat)
  | unaligned : Branch 25 26 (.Regidx 29) (.Regidx 0) 34 Ne
  | wordDone : Branch 27 20 (.Regidx 5) (.Regidx 29) 34 (fun x y => x.toNat < y.toNat)
  | byteDone : Branch 34 20 (.Regidx 5) (.Regidx 0) 41 Eq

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
  · by_cases taken : x = y
    · simpa only [if_pos taken] using execute_beq s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_beq s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x ≠ y
    · simpa only [if_pos taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x ≠ y
    · simpa only [if_pos taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bne s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : y.toNat ≤ x.toNat
    · simpa only [if_pos taken] using execute_bgeu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bgeu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
  · by_cases taken : x.toNat < y.toNat
    · simpa only [if_pos taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
    · simpa only [if_neg taken] using execute_bltu s _ x y _ _ _ _ pc readLeft readRight dest even compressed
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

end Libp2p.Copy.RISCV64
