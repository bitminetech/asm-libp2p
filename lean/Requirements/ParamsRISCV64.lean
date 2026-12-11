import Models.ParamsRISCV64
import Models.RISCV64Placement
import Reference.Params

namespace Libp2p.Params.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x13 | .x14 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Profile (s : Machine) : Prop :=
  (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
  (currentlyEnabled .Ext_M).run s = .ok true s ∧
  ∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s

def word (p : Placement) (s : Machine) (address : Address) : BitVec 64 :=
  mappedBytes (p.view s) address 8


structure Call where
  base : Address
  state : Address
  input : Address
  output : Address
  stop : Address
  extent : Nat
  topic : Address

def Call.usedAddress (c : Call) : Address := c.state + c.topic
def Call.flagsAddress (c : Call) : Address := c.usedAddress + 8
def Call.scoringAddress (c : Call) : Address := c.state + 920

def Call.index (c : Call) (p : Placement) (s : Machine) : Address := word p s c.input
def Call.tableField (c : Call) : Address := c.state + 1344
def Call.start (c : Call) (p : Placement) (s : Machine) : Address := word p s c.tableField

def Call.count (c : Call) (p : Placement) (s : Machine) : Nat :=
  (word p s (c.tableField + 8)).toNat

def Call.used (c : Call) (p : Placement) (s : Machine) : Address := word p s c.usedAddress
def Call.flags (c : Call) (p : Placement) (s : Machine) : Address := word p s c.flagsAddress
def Call.scoring (c : Call) (p : Placement) (s : Machine) : Address := word p s c.scoringAddress
def Call.result (c : Call) (p : Placement) (s : Machine) : Address :=
  Libp2p.Params.result (c.start p s) (c.index p s) (c.used p s) (c.flags p s) (c.scoring p s)

def Readable (c : Call) (address : Address) : Prop :=
  address = c.input ∨ address = c.tableField ∨ address = c.usedAddress ∨
  address = c.flagsAddress ∨ address = c.scoringAddress

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  layout : TopicAt.Layout c.extent (c.start p s).toNat (c.count p s)
  topicOffset : c.topic = c.start p s + c.index p s * 456
  sizeWord : (word p s c.state).toNat = c.extent
  indexValid : (c.index p s).toNat < c.count p s
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.extent⟩ : Region).Valid
  stateReadable : ∀ i < c.extent, p.readable (c.state + BitVec.ofNat 64 i)
  inputValid : (⟨c.input, 8⟩ : Region).Valid
  outputValid : (⟨c.output, 8⟩ : Region).Valid
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, Readable c a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, Readable c a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.output (p.physical c.output)
  contiguous : ∀ i < 8, p.physical (c.output + BitVec.ofNat 64 i) =
    p.physical c.output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical c.output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateReaders : ∀ a, Readable c a → ∀ i < 8, ∀ j < 8,
    p.physical (a + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateState : ∀ i < c.extent, ∀ j < 8,
    p.physical (c.state + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j

def path : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

def expectedEvent (c : Call) (site : Fin 20) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (c.input, 8)
    | 1 => some (c.tableField, 8)
    | 6 => some (c.usedAddress, 8)
    | 8 => some (c.flagsAddress, 8)
    | 12 => some (c.scoringAddress, 8)
    | 17 => some (c.output, 8)
    | _ => none⟩

end Libp2p.Params.RISCV64
