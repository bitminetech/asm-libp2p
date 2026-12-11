import Models.MplexHeaderRISCV64
import Equal.VarintPutRISCV64
import Proofs.VarintLengthRISCV64RAM

noncomputable section

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM (put LinuxMapping OrdinaryRead mappedBytes)
open Libp2p.VarintLength.RISCV64 (Encoding Site Machine DecodeProfile executeScalar)

omit placement in
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

omit placement in
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

omit placement in
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

omit placement in
private theorem zca_enabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := profile.compressed

omit placement in
private theorem landing_pads_disabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := profile.noLandingPads

omit placement in
/-- Scalar relative jumps follow the sign-extended immediate from the current PC. -/
private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

omit placement in
private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option linter.unusedSimpArgs false in
omit placement in
private theorem jump_fields (imm : BitVec 20) :
    Sail.BitVec.extractLsb (jumpWord imm) 6 0 = 0x6f#7 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 11 7 = 1#5 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 31 31 = imm.extractLsb' 19 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 30 21 = imm.extractLsb' 0 10 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 20 20 = imm.extractLsb' 10 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 19 12 = imm.extractLsb' 11 8 := by
  simp (config := {decide := true}) only [jumpWord, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.extractLsb'_eq_self, true_and]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
omit placement in
private theorem jump_decode (m : Machine) (imm : BitVec 20)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (jumpWord imm)).run m =
      .ok (.JAL (jumpOffset imm, .Regidx 1)) m := by
  obtain ⟨opcode, reg, sign, part0, part10, part11⟩ := jump_fields imm
  have neither : (Sail.BitVec.extractLsb (jumpWord imm) 14 0 ==
    0b110000000010011#15) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x13#7 by decide)
    rw [← opcode]
    simpa only [Sail.BitVec.extractLsb, BitVec.extractLsb,
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 7 ≤ 15), Nat.zero_add] using
      congrArg (fun w : BitVec 15 => w.extractLsb' 0 7) wrong
  have notHint : (Sail.BitVec.extractLsb (jumpWord imm) 19 0 == 0x00033#20) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x33#7 by decide)
    rw [← opcode]
    simpa only [Sail.BitVec.extractLsb, BitVec.extractLsb,
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 7 ≤ 20), Nat.zero_add] using
      congrArg (fun w : BitVec 20 => w.extractLsb' 0 7) wrong
  have notPause : (jumpWord imm == 0x0100000f#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x0f#7 by decide)
    rw [← opcode]
    exact congrArg (fun w : BitVec 32 => w.setWidth 7) wrong
  have immediate : (show BitVec 20 from imm.extractLsb' 19 1 ++ imm.extractLsb' 11 8 ++
      imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) = imm := by
    have hi := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 1) (by decide : 19 = 11 + 8)
    have mid := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 9) (by decide : 11 = 10 + 1)
    have lo := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 10) (by decide : 10 = 0 + 10)
    exact (congrArg (fun x => x ++ imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) hi).trans
      ((congrArg (fun x => x ++ imm.extractLsb' 0 10) mid).trans
        (lo.trans BitVec.extractLsb'_eq_self))
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, neither, notHint, notPause,
    landingPads, pause_enabled, opcode, reg, sign, part0, part10, part11,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [show encdec_reg_backwards_matches 1#5 = true by rfl]
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    Bool.and_false, ↓reduceIte, Bool.true_and, beq_self_eq_true, Bool.false_eq_true, if_false]
  change EStateM.Result.ok (instruction.JAL ((imm.extractLsb' 19 1 ++ imm.extractLsb' 11 8 ++
    imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) ++ 0#1, .Regidx 1)) m = _
  exact congrArg (fun x => EStateM.Result.ok (instruction.JAL (x ++ 0#1, .Regidx 1)) m) immediate

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first
    | exact jump_decode m _ landingPads
    | unfold encdec_compressed_backwards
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
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem linked_site {site : Site} (member : site ∈ sites) :
    (image.drop site.offset).take site.encoding.width = site.encoding.bytes := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit placement in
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

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [execute, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | rfl

omit placement in
private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := Discv5.RISCV64.LinuxRAM.read_put m r v

omit placement in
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


omit placement in
theorem execute_stack_adjust (s : Machine) (sp : BitVec 64) (imm : BitVec 12)
    (known : s.regs.get? .x2 = some sp) :
    (execute_ITYPE imm (.Regidx 2) (.Regidx 2) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x2 (sp + imm.signExtend 64)) := by
  have read : (rX_bits (.Regidx 2)).run s = .ok sp s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 sp known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

omit placement in
theorem execute_input_advance (s : Machine) (ptr : BitVec 64)
    (known : s.regs.get? .x10 = some ptr) :
    (execute_ITYPE 8 (.Regidx 10) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (ptr + 8#64)) := by
  have read : (rX_bits (.Regidx 10)).run s = .ok ptr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 ptr known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

omit placement in
theorem execute_output_advance (s : Machine) (ptr : BitVec 64)
    (known : s.regs.get? .x11 = some ptr) :
    (execute_ITYPE 24 (.Regidx 11) (.Regidx 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 (ptr + 24#64)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok ptr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 ptr known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

omit placement in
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

omit placement in
theorem execute_call (s : Machine) (pc link : BitVec 64) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (nextPC : s.regs.get? .nextPC = some link)
    (aligned : Sail.BitVec.access (pc + offset.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + offset.signExtend 64)) .x1 link) := by
  have next : (get_next_pc ()).run s = .ok link s := run_read s .nextPC link nextPC
  have current : (LeanRV64D.readReg .PC).run s = .ok pc s := run_read s .PC pc atPC
  have jump : (jump_to (pc + sign_extend (m := 64) offset)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + offset.signExtend 64)) :=
    permit_jump s (pc + offset.signExtend 64) aligned compressed
  simp only [execute_JAL, run_bind, next, current, jump, run_pure]
  rfl

omit placement in
theorem execute_stack_store (s after : Machine) (src : regidx) (imm : BitVec 12)
    (word : BitVec 64) (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (.Regidx 2) (imm.signExtend 64) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE imm src (.Regidx 2) 8).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

omit placement in
theorem execute_stack_load (s after : Machine) (dst : regidx) (imm : BitVec 12)
    (word : BitVec 64)
    (read : (vmem_read (.Regidx 2) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok word) s)
    (write : (wX_bits dst word).run s = .ok () after) :
    (execute_LOAD imm (.Regidx 2) dst false 8).run s = .ok (.Retire_Success ()) after := by
  have granted : (vmem_read (.Regidx 2) (sign_extend (m := 64) imm)
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension, write]
  rfl

omit placement in
theorem stack_read_from_RAM {mapping : LinuxMapping} {s : Machine} {sp offset address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some sp) (effective : sp + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 2#5) offset 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 2#5)).run s = .ok sp s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 sp pointer]
  have source : (get_transformed_data_addr (.Regidx 2#5) offset (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      effective, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

omit placement in
theorem stack_write_from_RAM {s : Machine} {sp offset address physical word : Address}
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some sp) (effective : sp + offset = address) :
    (vmem_write (.Regidx 2#5) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintLength.RISCV64.patchWord s physical word) := by
  have read : (rX_bits (.Regidx 2#5)).run s = .ok sp s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 sp pointer]
  have unmasked := ram.unmasked
  have writes  := Libp2p.VarintLength.RISCV64.virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

omit placement in
theorem execute_saved_return (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, landing]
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
    permit_jump s target aligned (compressed)]
  rfl


namespace Writer
open Libp2p.VarintPut.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

omit placement in
theorem deterministic {base stop : Address} {s t u : VarintPut.RISCV64.Machine}
    {sites : List Libp2p.VarintPut.RISCV64.Site}
    (a : FirstReturn base stop s sites t) (b : FirstReturn base stop s sites u) : t = u := by
  induction a generalizing u with
  | done _ _ =>
    cases b
    rfl
  | next site beforeReturn listed pc fetched decoded retired run ih =>
    cases b with
    | next _ _ _ _ _ _ retired' rest =>
      have agree := EStateM.Result.ok.inj (retired.symm.trans retired')
      have state := agree.2
      subst_vars
      exact ih rest

omit placement in
theorem call (p : Placement) (s : VarintPut.RISCV64.Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) (entry : Entry p s base input out target inputs output) :
    ∃ final, Run p s final base input out target ∧ outputBytes p s final input out ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧
      final.regs.get? .x10 = some 0#64 ∧ (trace p s input).length ≤ 67 := by
  obtain ⟨mem, run, frame, bytes⟩ := equal.memorySafety p s base input out target inputs output entry
  obtain ⟨abi, abiRun, ret, zero, _⟩ := equal.abi p s base input out target inputs output entry
  obtain ⟨_, _, bound, _⟩ := equal.termination p s base input out target inputs output entry
  have agree := deterministic abiRun run
  subst abi
  exact ⟨mem, run, bytes, frame, ret, zero, bound⟩

end Writer
end Libp2p.MplexHeader.RISCV64
