import Models.BehaviourPenaltyRISCV64Scalar
import Proofs.BehaviourPenaltyRISCV64Retire
import Proofs.RISCV64LinuxRAM

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinuxRAM (put run_read run_bind run_pure run_tick run_next_pc permit_jump)

set_option maxRecDepth 8192

private def legalExpansion (site : Site) : Bool :=
  match expand site.instr with
  | none | some (.ExecuteAs _) => true
  | _ => false

private theorem expansions : scalarSites.all legalExpansion = true := by decide +kernel

theorem execute_linked_site {site : Site} (member : site ∈ scalarSites) :
    executeLeaf site.instr = executeBase site.scalar := by
  obtain ⟨⟨offset, encoded, i⟩, _, rfl⟩ := List.mem_map.mp member
  have allowed := List.all_eq_true.mp expansions _ member
  cases expansion : expand i with
  | none => simp only [executeLeaf, lower, expansion]
  | some result =>
    cases result <;> simp_all [legalExpansion, executeLeaf, lower]

theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ scalarSites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeBase site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) :=
  retire_effect _ _ _ _ atPC (execute_linked_site member ▸ effect) atNext

theorem execute_register (s after : Machine) (lhs rhs dst : regidx) (op : rop) (a b : BitVec 64)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (write : (wX_bits dst (registerResult op a b)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_RTYPE, registerResult, run_bind, run_pure, left, right, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_immediate (s after : Machine) (src dst : regidx) (op : iop) (a : BitVec 64) (imm : BitVec 12)
    (read : (rX_bits src).run s = .ok a s)
    (write : (wX_bits dst (immediateResult op a imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_ITYPE, immediateResult, run_bind, run_pure, read, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_shift (s after : Machine) (src dst : regidx) (op : sop) (a : BitVec 64) (imm : BitVec 6)
    (read : (rX_bits src).run s = .ok a s)
    (write : (wX_bits dst (shiftResult op a imm)).run s = .ok () after) :
    (execute_SHIFTIOP imm src dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_SHIFTIOP, shiftResult, run_bind, run_pure, read, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_branch (s : Machine) (lhs rhs : regidx) (op : bop) (a b pc : BitVec 64) (imm : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhs lhs op).run s = .ok (.Retire_Success ())
      (if branchTaken op a b then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  cases op <;> simp only [execute_BTYPE, branchTaken, run_bind, run_pure, left, right, RETIRE_SUCCESS] <;>
    split <;> simp only [run_bind, run_read _ .PC _ atPC, jump, run_pure]

theorem execute_load (s after : Machine) (src dst : regidx) (word : BitVec 64)
    (read : (vmem_read src 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (write : (wX_bits dst word).run s = .ok () after) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  have offset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, asserted, offset, read, extension, write, run_pure, RETIRE_SUCCESS]

theorem execute_store (s after : Machine) (src dst : regidx) (word : BitVec 64)
    (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst 0#64 8 word (.Store .Data) false false false).run s = .ok (.Ok true) after) :
    (execute_STORE 0 src dst 8).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  have offset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read, offset]
  erw [low, write]
  rfl

theorem execute_upper (s after : Machine) (dst : regidx) (imm : BitVec 20)
    (write : (wX_bits dst (sign_extend (m := 64) (imm ++ 0#12))).run s = .ok () after) :
    (execute_UTYPE imm dst .LUI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_UTYPE, run_bind, run_pure, write, RETIRE_SUCCESS]

theorem execute_unlinked_jump (s : Machine) (pc next : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm zreg).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump := permit_jump s _ aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, jump]
  rfl

theorem execute_return (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPads]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

end Libp2p.BehaviourPenalty.RISCV64
