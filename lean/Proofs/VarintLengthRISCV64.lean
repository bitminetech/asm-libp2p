import Models.VarintLengthRISCV64

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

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
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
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
