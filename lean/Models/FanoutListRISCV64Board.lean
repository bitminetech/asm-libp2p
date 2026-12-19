import Models.CandidatesRISCV64Contract

noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)
open MuxRst.RISCV64 (patchU32)

/-- The SHA scalar board runs in machine mode. Keep the candidate scan's exact
    instruction and memory semantics while using that same privilege profile. -/
structure OrdinaryWordWrite (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 8 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : BitVec 64,
    (mem_write_value (.Physaddr physical) 8 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWord s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  machineMode : s.regs.get? .cur_privilege = some .Machine
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .Machine).run s = .ok mode s

structure OrdinaryU32Write (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 4 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : BitVec 32,
    (mem_write_value (.Physaddr physical) 4 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchU32 s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  machineMode : s.regs.get? .cur_privilege = some .Machine
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .Machine).run s = .ok mode s

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t
  registersPresent : ∀ r, (s.regs.get? r).isSome → (t.regs.get? r).isSome
  bytesPresent : ∀ n : Nat, (s.mem.get? n).isSome → (t.mem.get? n).isSome

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  tablePtr : s.regs.get? .x10 = some c.table
  columnPtr : s.regs.get? .x11 = some c.column
  countPtr : s.regs.get? .x12 = some c.count
  listPtr : s.regs.get? .x13 = some c.list
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  listValid : c.listMem.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  listAligned : c.list.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .Machine ∧ (translationMode .Machine).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ k < c.q.count,
    OrdinaryU32Write t (cell c.list k) (p.physical (cell c.list k))
  contiguous : ∀ a, c.writable a → ∀ i < 4,
    p.physical (address a i) = address (p.physical a) i
  resultWrite : ∀ t, Stable p s t →
    OrdinaryWordWrite t c.count (p.physical c.count)
  resultContiguous : ∀ i < 8, p.physical (address c.count i) = address (p.physical c.count) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  countValid : c.countMem.Valid
  countAligned : c.count.toNat % 8 = 0
  tableValid : c.tableMem.Valid
  tableAligned : c.table.toNat % 8 = 0
  columnValid : c.columnMem.Valid
  columnAligned : c.column.toNat % 8 = 0
  aligned : ∀ a n, c.readable a n → a.toNat % n = 0
  listApart : ∀ a n, c.readable a n → ∀ j < n, ∀ b, c.listMem.Contains b →
    p.physical (address a j) ≠ p.physical b
  distinct : ∀ a, c.listMem.Contains a → ¬c.countMem.Contains a
  transfer : Transfer (loadWord p s) c.count c.q
  inputs : Inputs (loadWord p s) (loadPeer p s) c.table c.column c.q


end Libp2p.Candidates.RISCV64.OnBoard
