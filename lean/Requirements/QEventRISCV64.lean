import Models.QEventRISCV64
import Models.VarintLengthRISCV64
import Models.RISCV64Placement
import Reference.QEvent

namespace Libp2p.QEvent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x10 | .x13 | .x14 | .x15 | .x16 | .x17 => true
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
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

def word (p : Placement) (s : Machine) (address : Address) : BitVec 64 :=
  mappedBytes (p.view s) address 8


structure Call where
  base : Address
  state : Address
  input : Address
  output : Address
  stop : Address
  request : Reservation

def Call.atState (c : Call) (offset : Nat) : Address := c.state + BitVec.ofNat 64 offset

inductive Readable (c : Call) : Address → Nat → Prop
  | kind : Readable c c.input 8
  | size : Readable c (c.input + 8) 8
  | extent : Readable c (c.atState 0) 8
  | count : Readable c (c.atState 16) 8

inductive Writable (c : Call) : Address → Prop
  | count : Writable c (c.atState 16)
  | last : Writable c (c.atState c.request.last)
  | size : Writable c (c.atState c.request.offset)
  | kind : Writable c (c.atState (c.request.offset + 8))
  | output : Writable c c.output

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  layout : c.request.Layout
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.request.header.size.toNat⟩ : Region).Valid
  inputValid : (⟨c.input, 16⟩ : Region).Valid
  outputValid : (⟨c.output, 8⟩ : Region).Valid
  stateReadable : ∀ i < c.request.header.size.toNat, p.readable (c.atState i)
  inputReadable : ∀ i < 16, p.readable (c.input + BitVec.ofNat 64 i)
  initialState : s.regs.get? .x10 = some c.state
  initialInput : s.regs.get? .x11 = some c.input
  initialOutput : s.regs.get? .x12 = some c.output
  kindWord : word p s c.input = c.request.request.kind
  sizeWord : word p s (c.input + 8) = c.request.request.size
  extentWord : word p s (c.atState 0) = c.request.header.size
  countWord : word p s (c.atState 16) = c.request.header.count
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.request.enough → Writable c a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.request.enough → Writable c a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.request.enough → Writable c a → ∀ i < 8,
    p.ordinary (p.physical a + BitVec.ofNat 64 i)
  separateStateCode : ∀ i < executableExtent, ∀ j < c.request.header.size.toNat,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical (c.atState j)
  separateStateInput : ∀ i < 16, ∀ j < c.request.header.size.toNat,
    p.physical (c.input + BitVec.ofNat 64 i) ≠ p.physical (c.atState j)
  separateStateReturn : ∀ i < 2, ∀ j < c.request.header.size.toNat,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical (c.atState j)
  separateOutputCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputState : ∀ i < c.request.header.size.toNat, ∀ j < 8,
    p.physical (c.atState i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputInput : ∀ i < 16, ∀ j < 8,
    p.physical (c.input + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j

def path (c : Call) : List (Fin 20) :=
  [0, 1, 2, 3, 4, 5, 6] ++
    (if c.request.enough then [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] else [18, 19])

def expectedEvent (c : Call) (site : Fin 20) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (false, c.input, 8)
    | 1 => some (false, c.input + 8, 8)
    | 2 => some (false, c.atState 0, 8)
    | 3 => some (false, c.atState 16, 8)
    | 10 => some (true, c.atState 16, 8)
    | 12 => some (true, c.atState c.request.last, 8)
    | 13 => some (true, c.atState c.request.offset, 8)
    | 14 => some (true, c.atState (c.request.offset + 8), 8)
    | 15 => some (true, c.output, 8)
    | _ => none⟩

end Libp2p.QEvent.RISCV64
