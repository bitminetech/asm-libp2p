import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .base 0x49853e03, .LOAD (1176,r 10,r 28,false,8), .LOAD (1176,r 10,r 28,false,8)⟩,
   ⟨4, .compressed 0x6218, .C_LD (0,c 4,c 6), .LOAD (0,r 12,r 14,false,8)⟩,
   ⟨6, .base 0x03c70733, .MUL (r 28,r 14,r 14,⟨.Low, .Signed, .Signed⟩), .MUL (r 28,r 14,r 14,⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨10, .base 0x5c853683, .LOAD (1480,r 10,r 13,false,8), .LOAD (1480,r 10,r 13,false,8)⟩,
   ⟨14, .base 0x03000e93, .ITYPE (48,r 0,r 29,.ADDI), .ITYPE (48,r 0,r 29,.ADDI)⟩,
   ⟨18, .base 0x03d70733, .MUL (r 29,r 14,r 14,⟨.Low, .Signed, .Signed⟩), .MUL (r 29,r 14,r 14,⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨22, .compressed 0x96ba, .C_ADD (r 13,r 14), .RTYPE (r 14,r 13,r 13,.ADD)⟩,
   ⟨24, .compressed 0x96aa, .C_ADD (r 13,r 10), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨26, .compressed 0x661c, .C_LD (1,c 4,c 7), .LOAD (8,r 12,r 15,false,8)⟩,
   ⟨28, .compressed 0x882e, .C_MV (r 16,r 11), .RTYPE (r 11,r 0,r 16,.ADD)⟩,
   ⟨30, .base 0x62053f03, .LOAD (1568,r 10,r 30,false,8), .LOAD (1568,r 10,r 30,false,8)⟩,
   ⟨34, .base 0x4a053f83, .LOAD (1184,r 10,r 31,false,8), .LOAD (1184,r 10,r 31,false,8)⟩,
   ⟨38, .base 0x020e0f63, .BTYPE (62,r 0,r 28,.BEQ), .BTYPE (62,r 0,r 28,.BEQ)⟩,
   ⟨42, .base 0x0086b283, .LOAD (8,r 13,r 5,false,8), .LOAD (8,r 13,r 5,false,8)⟩,
   ⟨46, .base 0x02f29763, .BTYPE (46,r 15,r 5,.BNE), .BTYPE (46,r 15,r 5,.BNE)⟩,
   ⟨50, .base 0x0006b283, .LOAD (0,r 13,r 5,false,8), .LOAD (0,r 13,r 5,false,8)⟩,
   ⟨54, .base 0x405f02b3, .RTYPE (r 5,r 30,r 5,.SUB), .RTYPE (r 5,r 30,r 5,.SUB)⟩,
   ⟨58, .base 0x03f2f163, .BTYPE (34,r 31,r 5,.BGEU), .BTYPE (34,r 31,r 5,.BGEU)⟩,
   ⟨62, .compressed 0x4301, .C_LI (0,r 6), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨64, .base 0x02f30463, .BTYPE (40,r 15,r 6,.BEQ), .BTYPE (40,r 15,r 6,.BEQ)⟩,
   ⟨68, .base 0x006803b3, .RTYPE (r 6,r 16,r 7,.ADD), .RTYPE (r 6,r 16,r 7,.ADD)⟩,
   ⟨72, .base 0x00668533, .RTYPE (r 6,r 13,r 10,.ADD), .RTYPE (r 6,r 13,r 10,.ADD)⟩,
   ⟨76, .base 0x0003c383, .LOAD (0,r 7,r 7,true,1), .LOAD (0,r 7,r 7,true,1)⟩,
   ⟨80, .base 0x01054503, .LOAD (16,r 10,r 10,true,1), .LOAD (16,r 10,r 10,true,1)⟩,
   ⟨84, .base 0x00a39463, .BTYPE (8,r 10,r 7,.BNE), .BTYPE (8,r 10,r 7,.BNE)⟩,
   ⟨88, .compressed 0x0305, .C_ADDI (1,r 6), .ITYPE (1,r 6,r 6,.ADDI)⟩,
   ⟨90, .compressed 0xb7dd, .C_J (-13), .JAL (-26,r 0)⟩,
   ⟨92, .base 0x03068693, .ITYPE (48,r 13,r 13,.ADDI), .ITYPE (48,r 13,r 13,.ADDI)⟩,
   ⟨96, .compressed 0x1e7d, .C_ADDI (-1,r 28), .ITYPE (-1,r 28,r 28,.ADDI)⟩,
   ⟨98, .compressed 0xb7d1, .C_J (-30), .JAL (-60,r 0)⟩,
   ⟨100, .compressed 0x4881, .C_LI (0,r 17), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨102, .compressed 0xa011, .C_J (2), .JAL (4,r 0)⟩,
   ⟨104, .compressed 0x4885, .C_LI (1,r 17), .ITYPE (1,r 0,r 17,.ADDI)⟩,
   ⟨106, .base 0x01163023, .STORE (0,r 17,r 12,8), .STORE (0,r 17,r 12,8)⟩,
   ⟨110, .compressed 0x4501, .C_LI (0,r 10), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨112, .compressed 0x8082, .C_JR (r 1), .JALR (0,r 1,r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (offset, dest) => some (execute_C_ADDI offset dest)
  | .C_J offset => some (execute_C_J offset)
  | other => GsReady.RISCV64.expand other

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

abbrev put := Discv5.RISCV64.LinuxRAM.put

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 120

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Fetch granules and optional data address observed at one instruction. -/
structure Observation where
  pc : BitVec 64
  granules : List (BitVec 64 × Nat)
  data : Option (BitVec 64 × Nat)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (offset, src, _, _, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 36) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 36) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 36) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 36) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 36) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

/-- A fetched trace stops on the first visit to the caller return PC. -/
inductive FirstReturn (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) : FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) :
      FirstReturn base stop before (observe base site before :: tail) final

end Libp2p.Dontwant.RISCV64
