import Models.StreamRISCV64
import Models.HandleRISCV64Schedule
import Reference.Stream
import Requirements.SlotRISCV64
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.Stream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (physicalApart privateStack stackRegion)
open VarintLength.RISCV64 (applyPeerWrites)

variable [placement : Placement]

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
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

abbrev Call.frame (c : Call) : Region := stackRegion c.stack
abbrev Call.state (c : Call) : Region := ⟨c.node, c.extent⟩
abbrev Call.arg (c : Call) : Region := ⟨c.input, 8⟩
abbrev Call.out (c : Call) : Region := ⟨c.output, 8⟩
abbrev Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨leaf c.base, Slot.RISCV64.executableExtent⟩

abbrev Call.descriptor (c : Call) : Address := privateStack c.stack
abbrev Call.returnSlot (c : Call) : Address := c.descriptor + 24#64

def Call.leafPC (c : Call) : Address := leaf c.base

def Call.readable (c : Call) (a : Address) : Prop :=
  a = c.input ∨ a = c.node + 1312#64 ∨ a = c.node + 1320#64 ∨ a = c.returnSlot ∨
    a = c.descriptor ∨ a = c.descriptor + 8#64 ∨ a = c.descriptor + 16#64 ∨
    ∃ offset : Nat, offset + 8 ≤ c.extent ∧ offset % 8 = 0 ∧ a = c.node + BitVec.ofNat 64 offset

def Call.frameWord (c : Call) (a : Address) : Prop :=
  a = c.descriptor ∨ a = c.descriptor + 8#64 ∨ a = c.descriptor + 16#64 ∨ a = c.returnSlot

def Call.initialWord (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Address :=
  mappedBytes (p.view s) c.input 8

structure Boundary (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.node
  inputPtr : s.regs.get? .x11 = some c.input
  outputPtr : s.regs.get? .x12 = some c.output
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  leafTextValid : c.leafText.Valid
  stateValid : c.state.Valid
  argValid : c.arg.Valid
  outValid : c.out.Valid
  frameValid : c.frame.Valid
  stackFits : 32 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  leafEven : c.leafPC.toNat % 2 = 0
  leafTarget : Sail.BitVec.access c.leafPC 0 = 0#1
  callerTarget : Sail.BitVec.access c.caller 0 = 0#1
  callerAway : ¬ c.text.Contains c.caller ∧ ¬ c.leafText.Contains c.caller
  stateAligned : c.node.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  geometry : Valid c.extent c.geometry
  tableWord : mappedBytes (p.view s) (c.node + 1312#64) 8 = BitVec.ofNat 64 c.geometry.start
  countWord : mappedBytes (p.view s) (c.node + 1320#64) 8 = Slot.countWord (slotTable c.geometry)
  profile : ∀ t, Stable p s t → Slot.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.leafText a n) →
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
  frameInjective : ∀ a b, c.frame.Contains a → c.frame.Contains b →
    a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.frame c.state
  frameInput : physicalApart p c.frame c.arg
  frameOutput : physicalApart p c.frame c.out
  frameText : physicalApart p c.frame c.text
  frameLeaf : physicalApart p c.frame c.leafText
  outputState : physicalApart p c.out c.state
  outputInput : physicalApart p c.out c.arg
  outputText : physicalApart p c.out c.text
  outputLeaf : physicalApart p c.out c.leafText
  textLeaf : physicalApart p c.text c.leafText

abbrev r (i : BitVec 5) : regidx := .Regidx i

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Loaded (c : Call) (p : Mapping) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  leaf : Slot.RISCV64.ImageMapped (p.view s) c.leafPC

abbrev Peer := Address × BitVec 8

def Call.loans (c : Call) : List Region := [c.text, c.leafText, c.frame, c.state, c.arg, c.out]

def PeerSafe (c : Call) (p : Mapping) (peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ reg ∈ c.loans, ∀ addr, reg.Contains addr → p.physical addr ≠ peer

def observed (base : Address) (i : Fin 15) (s : Machine) : Handle.RISCV64.Observation :=
  let pc := sitePC base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 12 => (s.regs.get? .x2).map fun p => (p + 24#64, 8)
    | 4 => (s.regs.get? .x10).map fun p => (p + 1312#64, 8)
    | 5 => (s.regs.get? .x2).map fun p => (p, 8)
    | 6 => (s.regs.get? .x10).map fun p => (p + 1320#64, 8)
    | 7 => (s.regs.get? .x2).map fun p => (p + 8#64, 8)
    | 9 => (s.regs.get? .x2).map fun p => (p + 16#64, 8)
    | _ => none⟩

def wrapperEvent (c : Call) (i : Fin 15) : Handle.RISCV64.Observation :=
  let pc := sitePC c.base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 12 => some (c.returnSlot, 8)
    | 4 => some (c.node + 1312#64, 8)
    | 5 => some (c.descriptor, 8)
    | 6 => some (c.node + 1320#64, 8)
    | 7 => some (c.descriptor + 8#64, 8)
    | 9 => some (c.descriptor + 16#64, 8)
    | _ => none⟩

def ClosedStep (c : Call) (p : Mapping) (i : Fin 15) (s t : Machine) : Prop :=
  observed c.base i s = wrapperEvent c i ∧
    ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites s writes) (applyPeerWrites t writes)

def leafCall (c : Call) : Slot.RISCV64.Call where
  base := c.leafPC
  state := c.node
  descriptor := c.descriptor
  input := c.input
  output := c.output
  stop := sequential c.base 11
  extent := c.extent
  table := slotTable c.geometry

def result (c : Call) (p : Mapping) (s : Machine) : Address :=
  BitVec.ofNat 64 (lookup c.geometry
    (fun offset => mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8)
    (c.initialWord p s))

end Libp2p.Stream.RISCV64
