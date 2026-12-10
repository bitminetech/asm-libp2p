import Models.YamuxHeaderRISCV64
import Models.RISCV64Placement

namespace Libp2p.YamuxHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 98

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Only the pinned Sail handlers used by the leaf are selected. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .STORE (imm, src, rs, width) => execute_STORE imm src rs width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

/-- Retire a decoded instruction, using its original encoded width. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

/-- A sequence of actual Sail fetch, decode and retirement steps. -/
inductive Replay (base : BitVec 64) : Machine → List Site → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Site} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Replay base after tail final) : Replay base before (site :: tail) final

def siteAt (index : Fin 25) : Site := sites[index.val]'(by exact index.isLt)
def sitePC (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

/-- The single-byte physical patch performed by an ordinary RAM store. -/
def patchByte (s : Machine) (physical : BitVec 64) (byte : BitVec 8) : Machine :=
  { s with mem := s.mem.insert physical.toNat byte }

/-- Stable translation, permission and data grants for one writable RAM byte. -/
structure OrdinaryByteWrite (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 1 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ byte : BitVec 8,
    (mem_write_value (.Physaddr physical) 1 byte (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchByte s physical byte)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (translationMode .User).run s = .ok mode s

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 | .x29 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

/-- Only physical backing of the output may change. -/
def OutputBacking (p : Placement) (output : Region) (physical : Address) : Prop :=
  ∃ a, output.Contains a ∧ p.physical a = physical

structure Frame (p : Placement) (output : Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ physical, ¬OutputBacking p output physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

/-- OS mapping grants remain valid for any state preserving architectural
    configuration and page-table metadata. This excludes intermediate-state
    assumptions about the value produced by a particular instruction. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (inputs : List Region) (output : Region) : Prop where
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 8) →
    a.toNat % 8 = 0 → ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 8) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ a, output.Contains a →
    OrdinaryByteWrite t a (p.physical a)
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)
  distinctOutput : ∀ a b, output.Contains a → output.Contains b →
    p.physical a = p.physical b → a = b

/-- Peer bytes belong to ordinary RAM and are disjoint from executable code,
input loans and the output extent, including all physical aliases. -/
structure PeerSafe (p : Placement) (base : Address) (inputs : List Region)
    (output : Region) (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ peer
  input : ∀ address, (∃ r ∈ inputs, Span r address 8) →
    ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ peer
  output : ∀ address, output.Contains address → peer ≠ p.physical address

/-- A scheduler may insert arbitrary permitted peer byte stores between instructions. -/
inductive Interleaves (base : Address) (safe : Address → Prop) : Machine → List Site → Machine → Prop
  | done (s : Machine) : Interleaves base safe s [] s
  | cpu {s t u : Machine} {event : Site} {events : List Site}
      (step : Replay base s [event] t) (rest : Interleaves base safe t events u) :
      Interleaves base safe s (event :: events) u
  | peer {s t : Machine} {events : List Site} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base safe (patchByte s a b) events t) :
      Interleaves base safe s events t

/-- Architectural timing allowlist for the scalar handlers in this call.
This classifies instructions; it does not establish a hardware latency model. -/
def timingAllowed : instruction → Bool
  | .LOAD _ | .STORE _ | .SHIFTIOP _ | .ITYPE _ | .JALR _ => true
  | _ => false

/-- The caller return PC is outside every helper instruction site. -/
def ReturnOutside (base target : Address) : Prop :=
  ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target

inductive FirstReturnInterleaves (base target : Address) (safe : Address → Prop) :
    Machine → List Site → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some target) :
      FirstReturnInterleaves base target safe s [] s
  | cpu {s t u : Machine} {site : Site} {events : List Site}
      (notReturned : s.regs.get? .PC ≠ some target) (step : Replay base s [site] t)
      (rest : FirstReturnInterleaves base target safe t events u) :
      FirstReturnInterleaves base target safe s (site :: events) u
  | peer {s t : Machine} {events : List Site} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : FirstReturnInterleaves base target safe (patchByte s a b) events t) :
      FirstReturnInterleaves base target safe s events t

end Libp2p.YamuxHeader.RISCV64
