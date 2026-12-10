import Proofs.VarintGetRISCV64Fetch
import Proofs.VarintPutRISCV64
import Proofs.VarintLengthRISCV64

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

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

theorem read_put (s : Machine) (r : Register) (v : RegisterType r) :
    (put s r v).regs.get? r = some v := by simp [Discv5.RISCV64.LinuxRAM.put]

theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl


theorem retire_effect (base : BitVec 64) (i : Index) (s updated : Machine) (target : BitVec 64)
    (atPC : s.regs.get? .PC = some (sitePC base i))
    (effect : (VarintPut.RISCV64.executeScalar (lower (siteAt i).instr)).run
      (prepared base i s) = .ok (.Retire_Success ()) updated)
    (next : updated.regs.get? .nextPC = some target) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true (put updated .PC target) := by
  have rpc : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ atPC
  have npc : (set_next_pc (sequential base i)).run s = .ok () (prepared base i s) := rfl
  have addr : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sequential base i := rfl
  simp only [retireDecoded, run_bind, rpc, addr, npc, effect, run_tick _ _ next, run_pure]

theorem read_zero (s : Machine) : (rX_bits (.Regidx 0)).run s = .ok 0 s := rfl

theorem execute_sll (s after : Machine) (rs₂ rs₁ dst : regidx) (x y : BitVec 64)
    (a : (rX_bits rs₁).run s = .ok x s)
    (b : (rX_bits rs₂).run s = .ok y s)
    (write : (wX_bits dst (x <<< (y.toNat % 64))).run s = .ok () after) :
    (execute_RTYPE rs₂ rs₁ dst .SLL).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, a, b, RETIRE_SUCCESS]
  have shift : Sail.shift_bits_left x
      (Sail.BitVec.extractLsb y ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0) =
        x <<< (y.toNat % 64) := by
    unfold Sail.shift_bits_left
    change x <<< (y.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [run_pure]
  rw [shift, write]

theorem execute_load_value {n : Nat} (s after : Machine) (rs dst : regidx)
    (offset : BitVec 12) (unsigned : Bool) (word : BitVec (8 * n))
    (width : n ≤ 8) (write : (wX_bits dst (extend_value unsigned word)).run s = .ok () after)
    (read : (vmem_read rs (sign_extend (m := 64) offset) n (.Load .Data) false false false).run s =
      .ok (.Ok word) s) :
    (execute_LOAD offset rs dst unsigned n).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    have h : n ≤ LeanRV64D.Functions.xlen_bytes := width
    simp [LeanRV64D.assert, PreSail.assert, h]
  simp only [execute_LOAD, run_bind, asserted, read, write, run_pure, RETIRE_SUCCESS]

set_option linter.unusedSimpArgs false in
theorem execute_store_value (s after : Machine) (rs src : regidx) (offset : BitVec 12)
    (word : BitVec 64) (source : (rX_bits src).run s = .ok word s)
    (write : (vmem_write rs (sign_extend (m := 64) offset) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE offset src rs 8).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, asserted, source, run_pure]
  erw [low, write]
  rfl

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

theorem read_put_other (s : Machine) (r q : Register) (v : RegisterType r) (apart : q ≠ r) :
    (put s r v).regs.get? q = s.regs.get? q := Discv5.RISCV64.LinuxRAM.read_put_other s r q v apart

theorem put_mem (s : Machine) (r : Register) (v : RegisterType r) : (put s r v).mem = s.mem := rfl

theorem read_x1 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x1 = some word) :
    (rX_bits (.Regidx 1)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 word known]

theorem read_x5 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x5 = some word) :
    (rX_bits (.Regidx 5)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]

theorem read_x6 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x6 = some word) :
    (rX_bits (.Regidx 6)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]

theorem read_x10 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x10 = some word) :
    (rX_bits (.Regidx 10)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 word known]

theorem read_x11 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x11 = some word) :
    (rX_bits (.Regidx 11)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 word known]

theorem read_x12 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x12 = some word) :
    (rX_bits (.Regidx 12)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 word known]

theorem read_x13 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x13 = some word) :
    (rX_bits (.Regidx 13)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 word known]

theorem read_x14 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x14 = some word) :
    (rX_bits (.Regidx 14)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 word known]

theorem read_x15 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x15 = some word) :
    (rX_bits (.Regidx 15)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 word known]

theorem read_x16 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x16 = some word) :
    (rX_bits (.Regidx 16)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 word known]

theorem read_x17 (s : Machine) (word : BitVec 64) (known : s.regs.get? .x17 = some word) :
    (rX_bits (.Regidx 17)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 word known]

theorem write_x5 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 5) word).run s = .ok () (put s .x5 word) := rfl

theorem write_x6 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 6) word).run s = .ok () (put s .x6 word) := rfl

theorem write_x10 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 10) word).run s = .ok () (put s .x10 word) := rfl

theorem write_x11 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 11) word).run s = .ok () (put s .x11 word) := rfl

theorem write_x13 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 13) word).run s = .ok () (put s .x13 word) := rfl

theorem write_x14 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 14) word).run s = .ok () (put s .x14 word) := rfl

theorem write_x15 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 15) word).run s = .ok () (put s .x15 word) := rfl

theorem write_x16 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 16) word).run s = .ok () (put s .x16 word) := rfl

theorem write_x17 (s : Machine) (word : BitVec 64) :
    (wX_bits (.Regidx 17) word).run s = .ok () (put s .x17 word) := rfl

end Libp2p.VarintGet.RISCV64
