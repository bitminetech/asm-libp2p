import Models.StreamConnRISCV64
import Models.RISCV64Placement
import Reference.StreamConn

namespace Libp2p.StreamConn.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x13 => true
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
  stream : Address

def Call.ownerAddress (c : Call) : Address := c.state + c.stream + 8

def Call.index (c : Call) (p : Placement) (s : Machine) : Address := word p s c.ownerAddress

def Call.streamStart (c : Call) (p : Placement) (s : Machine) : Nat :=
  (word p s (c.state + BitVec.ofNat 64 streamStartField)).toNat

def Call.streamCount (c : Call) (p : Placement) (s : Machine) : Nat :=
  (word p s (c.state + BitVec.ofNat 64 streamCountField)).toNat

def Call.tableField (c : Call) : Address := c.state + BitVec.ofNat 64 connectionStartField

def Call.start (c : Call) (p : Placement) (s : Machine) : Address := word p s c.tableField

def Call.count (c : Call) (p : Placement) (s : Machine) : Nat :=
  (word p s (c.tableField + 8)).toNat

def Call.result (c : Call) (p : Placement) (s : Machine) : Address :=
  BitVec.ofNat 64 (slotOffset (c.start p s).toNat connectionStride (c.index p s).toNat)

def Readable (c : Call) (address : Address) : Prop :=
  address = c.input ∨ address = c.ownerAddress ∨ address = c.tableField

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  layout : Table c.extent (c.start p s).toNat (c.count p s) connectionStride maxConnections
  streamLayout : Table c.extent (c.streamStart p s) (c.streamCount p s) streamStride maxStreams
  streamWord : word p s c.input = c.stream
  streamRecord : ∃ i < c.streamCount p s, c.stream.toNat = slotOffset (c.streamStart p s) streamStride i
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

def path : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def expectedEvent (c : Call) (site : Fin 10) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (c.input, 8)
    | 2 => some (c.ownerAddress, 8)
    | 3 => some (c.tableField, 8)
    | 7 => some (c.output, 8)
    | _ => none⟩

end Libp2p.StreamConn.RISCV64
