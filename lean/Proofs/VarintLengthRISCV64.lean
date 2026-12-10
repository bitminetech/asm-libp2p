import Models.VarintLengthRISCV64

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

/-- The decoded compressed count initializer executes as its scalar ADDI expansion. -/
theorem execute_initialize (s : Machine) :
    (execute_ITYPE 1 (.Regidx 0) (.Regidx 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 1#64) := rfl

/-- The constant threshold instruction establishes 128. -/
theorem execute_threshold (s : Machine) :
    (execute_ITYPE 128 (.Regidx 0) (.Regidx 7) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 128#64) := rfl

/-- The compressed return status initializer establishes zero. -/
theorem execute_zero (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

theorem image_bytes : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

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

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 10) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 word) := by
  have granted : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A granted eight-byte store writes the length selected by x6. -/
theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x6 = some word)
    (write : (vmem_write (.Regidx 11) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 6) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 6)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift (s : Machine) (a : BitVec 64) (known : s.regs.get? .x5 = some a) :
    (execute_SHIFTIOP 7 (.Regidx 5) (.Regidx 5) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (a >>> 7)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop increments the encoded length. -/
theorem execute_increment (s : Machine) (a : BitVec 64) (known : s.regs.get? .x6 = some a) :
    (execute_ITYPE 1 (.Regidx 6) (.Regidx 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem zca_enabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  have cEnabled : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    have cBit : _get_Misa_C 0x800000000014112d#64 = 1#1 := rfl
    simp [run_map, run_read m .misa _ profile.misa, cBit, hartSupports,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [currentlyEnabled.eq_def]
  simp [run_map, cEnabled, hartSupports]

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
/-- The unsigned comparison branches to the output when the value is below 128. -/
theorem execute_branch (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (atValue : s.regs.get? .x5 = some value) (atThreshold : s.regs.get? .x7 = some 128#64)
    (aligned : Sail.BitVec.access (pc + 12#64) 0 = 0#1) (profile : DecodeProfile s) :
    (execute_BTYPE 12 (.Regidx 7#5) (.Regidx 5#5) .BLTU).run s =
      .ok (.Retire_Success ()) (if value.toNat < 128 then put s .nextPC (pc + 12#64) else s) := by
  have reada : (rX_bits (.Regidx 5#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 value atValue]
  have readb : (rX_bits (.Regidx 7#5)).run s = .ok 128#64 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 128#64 atThreshold]
  have immediate : sign_extend (m := 64) 12#13 = 12#64 := rfl
  have branch := permit_jump s (pc + 12#64) aligned (zca_enabled s profile)
  by_cases take : value.toNat < 128 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, immediate, branch, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

private theorem landing_pads_disabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have csr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports]
  have mlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_read m .mseccfg 0 profile.security, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [run_map, csr, mlpe, run_read m .cur_privilege .Machine profile.privilege, hartSupports]

/-- Scalar relative jumps follow the sign-extended immediate from the current PC. -/
theorem execute_relative_jump (s : Machine) (current next target : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (destination : current + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1) (profile : DecodeProfile s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump : (jump_to (current + sign_extend (m := 64) imm)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [destination]
    exact permit_jump s target aligned (zca_enabled s profile)
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC current atPC, jump]
  rfl

/-- The compressed jump returns from offset 20 to the comparison at offset 10. -/
theorem execute_back (s : Machine) (current next : BitVec 64)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current - 10#64) 0 = 0#1) (profile : DecodeProfile s) :
    (execute_JAL 2097142#21 (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current - 10#64)) := by
  have immediate : sign_extend (m := 64) 2097142#21 = -10#64 := by decide +kernel
  have destination : current + sign_extend (m := 64) 2097142#21 = current - 10#64 := by
    rw [immediate, BitVec.sub_eq_add_neg]
  exact execute_relative_jump s current next (current - 10#64) 2097142#21 atPC atNext destination aligned profile

/-- The compressed return follows the aligned link register. -/
theorem execute_return (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1) (profile : DecodeProfile s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, landing_pads_disabled s profile]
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
    permit_jump s target aligned (zca_enabled s profile)]
  rfl

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem decoded_at (m : Machine) (profile : DecodeProfile m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m :=
  decoded_with_extensions m (zca_enabled m profile) (landing_pads_disabled m profile) member

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem linked_site {site : Site} (member : site ∈ sites) :
    (image.drop site.offset).take site.encoding.width = site.encoding.bytes := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt image site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [executeLeaf, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | rfl

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := by simp [put]

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- A decoded site retires with its actual instruction width. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]

/-- The pinned Sail decoder reads the linked instruction bytes at the recorded offset and
produces the corresponding instruction and width without changing architectural state. -/
theorem decode_linked (bytes : List (BitVec 8)) (m : Machine) (image : bytes = image)
    (profile : DecodeProfile m) {site : Site} (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [image, encoding_at member]
  simp [decoded_at m profile member]

/-- Instruction-specific Sail definitions determine the expansion of the compressed sites. -/
theorem compressed_expansion {site : Site} (member : site ∈ sites)
    (compressed : site.encoding.width = 2) :
    expand site.instr = some (.ExecuteAs site.scalar) := by
  have h := scalar_at member
  cases shape : site.encoding with
  | compressed => simpa [shape] using h
  | base =>
    simp [Encoding.width, shape] at compressed


end Libp2p.VarintLength.RISCV64
