import Models.AppStreamRISCV64
import Models.HandleRISCV64Schedule
import Reference.AppStream
import Requirements.StreamRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (physicalApart privateStack stackRegion)
open VarintLength.RISCV64 (applyPeerWrites)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

abbrev Geometry := Stream.Geometry

structure Call where
  base : Address
  node : Address
  input : Address
  output : Address
  stack : Address
  caller : Address
  extent : Nat
  geometry : Geometry

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.frameBase (c : Call) : Address := c.stack - 32
def Call.wholeFrame (c : Call) : Region := ⟨c.stack - 64, 64⟩
abbrev Call.state (c : Call) : Region := ⟨c.node, c.extent⟩
abbrev Call.arg (c : Call) : Region := ⟨c.input, 8⟩
abbrev Call.out (c : Call) : Region := ⟨c.output, 8⟩
abbrev Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.streamText (c : Call) : Region := ⟨leaf c.base, Stream.RISCV64.executableExtent⟩
def Call.slotText (c : Call) : Region := ⟨Stream.RISCV64.leaf (leaf c.base), Slot.RISCV64.executableExtent⟩
def Call.frameAt (c : Call) (off : Nat) : Address := c.stack - 64 + BitVec.ofNat 64 off
def Call.slot (c : Call) (off : Nat) : Address := c.frameBase + BitVec.ofNat 64 off

def Call.streamCall (c : Call) : Stream.RISCV64.Call :=
  ⟨leaf c.base, c.node, c.input, c.slot 16, c.frameBase, sequential c.base 5, c.extent, c.geometry⟩

def Call.frameWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 8, a = c.frameAt (i.val * 8)

def Call.readable (c : Call) (a : Address) : Prop :=
  a = c.input ∨ c.frameWord a ∨
  ∃ offset : Nat, offset + 8 ≤ c.extent ∧ offset % 8 = 0 ∧ a = c.node + BitVec.ofNat 64 offset

def Call.handle (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Address :=
  mappedBytes (p.view s) c.input 8

def Call.wordAt (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) (offset : Nat) : Address :=
  mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8

def Call.live (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Nat :=
  Stream.lookup c.geometry (c.wordAt p s) (c.handle p s)

def Call.result (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Address :=
  BitVec.ofNat 64 (lookup c.geometry (c.wordAt p s) (c.handle p s))

structure Boundary (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.node
  inputPtr : s.regs.get? .x11 = some c.input
  outputPtr : s.regs.get? .x12 = some c.output
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  streamTextValid : c.streamText.Valid
  slotTextValid : c.slotText.Valid
  stateValid : c.state.Valid
  argValid : c.arg.Valid
  outValid : c.out.Valid
  frameValid : c.wholeFrame.Valid
  stackFits : 64 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  streamEven : (leaf c.base).toNat % 2 = 0
  streamTarget : Sail.BitVec.access (leaf c.base) 0 = 0#1
  slotEven : (Stream.RISCV64.leaf (leaf c.base)).toNat % 2 = 0
  slotTarget : Sail.BitVec.access (Stream.RISCV64.leaf (leaf c.base)) 0 = 0#1
  callerTarget : Sail.BitVec.access c.caller 0 = 0#1
  callerAway : ¬ c.text.Contains c.caller ∧ ¬ c.streamText.Contains c.caller ∧ ¬ c.slotText.Contains c.caller
  stateAligned : c.node.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  geometry : Stream.Valid c.extent c.geometry
  tableWord : mappedBytes (p.view s) (c.node + 1312#64) 8 = BitVec.ofNat 64 c.geometry.start
  countWord : mappedBytes (p.view s) (c.node + 1320#64) 8 = Slot.countWord (Stream.slotTable c.geometry)
  profile : ∀ t, Stable p s t → Slot.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.streamText a n ∨ Span c.slotText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.frameWord a ∨ a = c.output →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.frameWord a ∨ a = c.output → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.frameWord a ∨ a = c.output → ∀ i < 8,
    p.ordinary (p.physical a + BitVec.ofNat 64 i)
  frameInjective : ∀ a b, c.wholeFrame.Contains a → c.wholeFrame.Contains b →
    a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.wholeFrame c.state
  frameInput : physicalApart p c.wholeFrame c.arg
  frameOutput : physicalApart p c.wholeFrame c.out
  frameText : physicalApart p c.wholeFrame c.text
  frameStream : physicalApart p c.wholeFrame c.streamText
  frameSlot : physicalApart p c.wholeFrame c.slotText
  outputState : physicalApart p c.out c.state
  outputInput : physicalApart p c.out c.arg
  outputText : physicalApart p c.out c.text
  outputStream : physicalApart p c.out c.streamText
  outputSlot : physicalApart p c.out c.slotText
  textStream : physicalApart p c.text c.streamText
  textSlot : physicalApart p c.text c.slotText
  streamSlot : physicalApart p c.streamText c.slotText

abbrev r (i : BitVec 5) : regidx := .Regidx i

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Loaded (c : Call) (p : Mapping) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  stream : Stream.RISCV64.ImageMapped (p.view s) (leaf c.base)
  slot : Slot.RISCV64.ImageMapped (p.view s) (Stream.RISCV64.leaf (leaf c.base))

abbrev Peer := Address × BitVec 8

def Call.loans (c : Call) : List Region := [c.text, c.streamText, c.slotText, c.wholeFrame, c.state, c.arg, c.out]

def PeerSafe (c : Call) (p : Mapping) (peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ reg ∈ c.loans, ∀ addr, reg.Contains addr → p.physical addr ≠ peer

def observed (base : Address) (i : Fin 23) (s : Machine) : Handle.RISCV64.Observation :=
  let pc := sitePC base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 20 => (s.regs.get? .x2).map fun p => (p + 24, 8)
    | 2 | 6 => (s.regs.get? .x2).map fun p => (p, 8)
    | 3 | 7 => (s.regs.get? .x2).map fun p => (p + 8, 8)
    | 8 => (s.regs.get? .x2).map fun p => (p + 16, 8)
    | 11 => (s.regs.get? .x5).map fun p => (p + 32, 8)
    | 14 => (s.regs.get? .x5).map fun p => (p + 24, 8)
    | 18 => (s.regs.get? .x6).map fun p => (p, 8)
    | _ => none⟩

def wrapperEvent (c : Call) (slot : Nat) (i : Fin 23) : Handle.RISCV64.Observation :=
  let pc := sitePC c.base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 20 => some (c.slot 24, 8)
    | 2 | 6 => some (c.slot 0, 8)
    | 3 | 7 => some (c.slot 8, 8)
    | 8 => some (c.slot 16, 8)
    | 11 => some (c.node + BitVec.ofNat 64 (slot + kindField), 8)
    | 14 => some (c.node + BitVec.ofNat 64 (slot + flagsField), 8)
    | 18 => some (c.output, 8)
    | _ => none⟩

def ClosedStep (c : Call) (p : Mapping) (slot : Nat) (i : Fin 23) (s t : Machine) : Prop :=
  observed c.base i s = wrapperEvent c slot i ∧
    ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites s writes) (applyPeerWrites t writes)

def prefixPath : List (Fin 23) := [0, 1, 2, 3, 4, 5]

def suffixPath (c : Call) (p : Mapping) (s : Machine) : List (Fin 23) :=
  let slot := c.live p s
  [6, 7, 8, 9] ++
    (if slot = 0 then [] else
      [10, 11, 12, 13] ++
        (if c.wordAt p s (slot + kindField) = applicationKind then
          [14, 15, 16] ++ (if reported (c.wordAt p s (slot + flagsField)) then [] else [17])
        else [17])) ++ [18, 19, 20, 21, 22]

end Libp2p.AppStream.RISCV64
