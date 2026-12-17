import Models.MuxRstRISCV64RAM
import Requirements.MsPutRISCV64Equal
import Requirements.MplexHeaderRISCV64Equal
import Models.CandidatesRISCV64
import Requirements.Candidates
noncomputable section
namespace Libp2p.Candidates.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  list : Address
  count : Address
  table : Address
  column : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.listMem (c : Call) : Region := ⟨c.list,4*c.q.count⟩
def Call.countMem (c : Call) : Region := ⟨c.count,48⟩
def Call.tableMem (c : Call) : Region := ⟨c.table,184*c.q.count⟩

def Call.columnMem (c : Call) : Region := ⟨c.column,columnBytes c.q⟩
def Call.result (c : Call) : Region := ⟨c.count,8⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.tableMem.Contains a ∨ c.columnMem.Contains a ∨
  (c.countMem.Contains a ∧ ¬c.result.Contains a) ∨ ∃ i < 2, a = address c.caller i
def Call.owned (c : Call) (a : Address) := c.listMem.Contains a ∨ c.result.Contains a
def Call.writable (c : Call) (a : Address) := ∃ k < c.q.count, a = cell c.list k
def Call.readable (c : Call) := Source c.table c.column c.count c.q

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def loadPeer (p : Mapping) (s : Machine) (a : Word) : Index := mappedBytes (p.view s) a 4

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
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ k < c.q.count,
    MuxRst.RISCV64.OrdinaryU32Write t (cell c.list k) (p.physical (cell c.list k))
  contiguous : ∀ a, c.writable a → ∀ i < 4,
    p.physical (address a i) = address (p.physical a) i
  resultWrite : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.count (p.physical c.count)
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

def event (base : Address) (i : Fin 80) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

end Libp2p.Candidates.RISCV64
