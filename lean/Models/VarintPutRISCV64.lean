import LeanRV64D.InstsEnd
import LeanRV64D.Fetch

noncomputable section
namespace Libp2p.VarintPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

/-- Candidate bytes from the linked Linux runner, including resolved branches.
    This image is not yet tied to the production archive and linker. -/
def image : List UInt8 :=
  [0x10,0x61,0x23,0xb4,0x05,0x00,0x23,0xb8,0x05,0x00,0x93,0x86,0x85,0x00,
   0x13,0x07,0x00,0x08,0x63,0x69,0xe6,0x00,0x13,0x65,0x06,0x08,0x23,0x80,
   0xa6,0x00,0x85,0x06,0x1d,0x82,0xc5,0xbf,0x23,0x80,0xc6,0x00,0x85,0x06,
   0x8d,0x8e,0xe1,0x16,0x94,0xe1,0x01,0x45,0x82,0x80]

theorem image_length : image.length = 52 := by decide +kernel

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.bytes : Encoding → List UInt8
  | .compressed word => (List.range 2).map (fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8))
  | .base word => (List.range 4).map (fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8))

/-- Ordered words whose Sail decodes are checked below. -/
def encodings : List Encoding :=
  [.compressed 0x6110, .base 0x0005b423, .base 0x0005b823,
   .base 0x00858693, .base 0x08000713, .base 0x00e66963,
   .base 0x08066513, .base 0x00a68023, .compressed 0x0685,
   .compressed 0x821d, .compressed 0xbfc5, .base 0x00c68023,
   .compressed 0x0685, .compressed 0x8e8d, .compressed 0x16e1,
   .compressed 0xe194, .compressed 0x4501, .compressed 0x8082]

theorem image_is_encodings : image = encodings.flatMap Encoding.bytes := by decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem decode_input (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6110).run m =
      .ok (.C_LD (0, .Cregidx 2, .Cregidx 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
/-- The two fixed-width zero stores in the function prologue. -/
theorem decode_clear (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0005b423).run m = .ok (.STORE (8, .Regidx 0, .Regidx 11, 8)) m ∧
    (encdec_backwards 0x0005b823).run m = .ok (.STORE (16, .Regidx 0, .Regidx 11, 8)) m := by
  constructor <;> unfold encdec_backwards <;>
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  all_goals rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
/-- Decode the base-width arithmetic, branch and byte stores. -/
theorem decode_body_base (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00858693).run m = .ok (.ITYPE (8, .Regidx 11, .Regidx 13, .ADDI)) m ∧
    (encdec_backwards 0x08000713).run m = .ok (.ITYPE (128, .Regidx 0, .Regidx 14, .ADDI)) m ∧
    (encdec_backwards 0x00e66963).run m = .ok (.BTYPE (18, .Regidx 14, .Regidx 12, .BLTU)) m ∧
    (encdec_backwards 0x08066513).run m = .ok (.ITYPE (128, .Regidx 12, .Regidx 10, .ORI)) m ∧
    (encdec_backwards 0x00a68023).run m = .ok (.STORE (0, .Regidx 10, .Regidx 13, 1)) m ∧
    (encdec_backwards 0x00c68023).run m = .ok (.STORE (0, .Regidx 12, .Regidx 13, 1)) m := by
  repeat' constructor
  all_goals
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
/-- Decode the compressed loop arithmetic and return path. -/
theorem decode_body_compressed (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0685).run m = .ok (.C_ADDI (1, .Regidx 13)) m ∧
    (encdec_compressed_backwards 0x821d).run m = .ok (.C_SRLI (7, .Cregidx 4)) m ∧
    (encdec_compressed_backwards 0xbfc5).run m = .ok (.C_J (-8)) m ∧
    (encdec_compressed_backwards 0x8e8d).run m = .ok (.C_SUB (.Cregidx 5, .Cregidx 3)) m ∧
    (encdec_compressed_backwards 0x16e1).run m = .ok (.C_ADDI (-8, .Regidx 13)) m ∧
    (encdec_compressed_backwards 0xe194).run m = .ok (.C_SD (0, .Cregidx 3, .Cregidx 5)) m ∧
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, .Regidx 10)) m ∧
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (.Regidx 1)) m := by
  repeat' constructor
  all_goals
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
    rfl

/-- Compressed instructions expand to the corresponding scalar semantics. -/
theorem expand_compressed :
    execute_C_LD 0 (.Cregidx 2) (.Cregidx 4) = .ExecuteAs (.LOAD (0, .Regidx 10, .Regidx 12, false, 8)) ∧
    execute_C_ADDI 1 (.Regidx 13) = .ExecuteAs (.ITYPE (1, .Regidx 13, .Regidx 13, .ADDI)) ∧
    execute_C_SRLI 7 (.Cregidx 4) = .ExecuteAs (.SHIFTIOP (7, .Regidx 12, .Regidx 12, .SRLI)) ∧
    execute_C_J (-8) = .ExecuteAs (.JAL (-16, .Regidx 0)) ∧
    execute_C_SUB (.Cregidx 5) (.Cregidx 3) = .ExecuteAs (.RTYPE (.Regidx 11, .Regidx 13, .Regidx 13, .SUB)) ∧
    execute_C_ADDI (-8) (.Regidx 13) = .ExecuteAs (.ITYPE (-8, .Regidx 13, .Regidx 13, .ADDI)) ∧
    execute_C_SD 0 (.Cregidx 3) (.Cregidx 5) = .ExecuteAs (.STORE (0, .Regidx 13, .Regidx 11, 8)) ∧
    execute_C_LI 0 (.Regidx 10) = .ExecuteAs (.ITYPE (0, .Regidx 0, .Regidx 10, .ADDI)) ∧
    execute_C_JR (.Regidx 1) = .ExecuteAs (.JALR (0, .Regidx 1, .Regidx 0)) := by
  repeat' constructor
  all_goals rfl

def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction

def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, .Cregidx 2, .Cregidx 4)⟩,
   ⟨2, .base 0x0005b423, .STORE (8, .Regidx 0, .Regidx 11, 8)⟩,
   ⟨6, .base 0x0005b823, .STORE (16, .Regidx 0, .Regidx 11, 8)⟩,
   ⟨10, .base 0x00858693, .ITYPE (8, .Regidx 11, .Regidx 13, .ADDI)⟩,
   ⟨14, .base 0x08000713, .ITYPE (128, .Regidx 0, .Regidx 14, .ADDI)⟩,
   ⟨18, .base 0x00e66963, .BTYPE (18, .Regidx 14, .Regidx 12, .BLTU)⟩,
   ⟨22, .base 0x08066513, .ITYPE (128, .Regidx 12, .Regidx 10, .ORI)⟩,
   ⟨26, .base 0x00a68023, .STORE (0, .Regidx 10, .Regidx 13, 1)⟩,
   ⟨30, .compressed 0x0685, .C_ADDI (1, .Regidx 13)⟩,
   ⟨32, .compressed 0x821d, .C_SRLI (7, .Cregidx 4)⟩,
   ⟨34, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨36, .base 0x00c68023, .STORE (0, .Regidx 12, .Regidx 13, 1)⟩,
   ⟨40, .compressed 0x0685, .C_ADDI (1, .Regidx 13)⟩,
   ⟨42, .compressed 0x8e8d, .C_SUB (.Cregidx 5, .Cregidx 3)⟩,
   ⟨44, .compressed 0x16e1, .C_ADDI (-8, .Regidx 13)⟩,
   ⟨46, .compressed 0xe194, .C_SD (0, .Cregidx 3, .Cregidx 5)⟩,
   ⟨48, .compressed 0x4501, .C_LI (0, .Regidx 10)⟩,
   ⟨50, .compressed 0x8082, .C_JR (.Regidx 1)⟩]

theorem sites_encodings : sites.map Site.encoding = encodings := by decide +kernel


/-- Sail's compressed-width classifier reads instructions from the candidate bytes. -/
def encodingAt (bytes : List (BitVec 8)) (offset : Nat) : Option Encoding := do
  let lo := (← bytes[offset + 1]?) ++ (← bytes[offset]?)
  if isRVC lo then
    return .compressed lo
  else
    return .base ((← bytes[offset + 3]?) ++ (← bytes[offset + 2]?) ++ lo)

theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt (image.map UInt8.toBitVec) site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem decoded_site (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  have input := decode_input m compressed
  have clear := decode_clear m landingPads
  have base := decode_body_base m landingPads
  have rest := decode_body_compressed m compressed
  obtain ⟨clear1, clear2⟩ := clear
  obtain ⟨base1, base2, base3, base4, base5, base6⟩ := base
  obtain ⟨rest1, rest2, rest3, rest4, rest5, rest6, rest7, rest8⟩ := rest
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Encoding.decode] <;> assumption

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, base, dst) => some (execute_C_LD imm base dst)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

def lower (i : instruction) : instruction :=
  match expand i with
  | some (.ExecuteAs scalar) => scalar
  | _ => i

/-- Sail handlers for this function's decoded instructions. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .STORE (imm, src, rs, width) => execute_STORE imm src rs width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

/-- Retire one decoded instruction at its original width. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeScalar (lower i) with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

end Libp2p.VarintPut.RISCV64
