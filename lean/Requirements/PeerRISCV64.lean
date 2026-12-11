import Models.PeerRISCV64
import Models.HandleRISCV64Schedule
import Reference.Peer
import Requirements.SlotRISCV64
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.Peer.RISCV64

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
  raw : Address

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.frame (c : Call) : Region := ⟨c.stack - 64#64, 64⟩
abbrev Call.state (c : Call) : Region := ⟨c.node, c.extent⟩
abbrev Call.arg (c : Call) : Region := ⟨c.input, 8⟩
abbrev Call.out (c : Call) : Region := ⟨c.output, 8⟩
abbrev Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨leaf c.base, Slot.RISCV64.executableExtent⟩

abbrev Call.descriptor (c : Call) : Address := c.frame.base
abbrev Call.returnSlot (c : Call) : Address := c.descriptor + 56#64
abbrev Call.temporary (c : Call) : Address := c.descriptor + 40#64
abbrev Call.gateAddress (c : Call) : Address := c.node + c.raw + 4#64

def Call.leafPC (c : Call) : Address := leaf c.base

def Call.readable (c : Call) (a : Address) : Prop :=
  a = c.input ∨ a = c.node + 1328#64 ∨ a = c.node + 1336#64 ∨
    (∃ i : Fin 8, a = c.descriptor + BitVec.ofNat 64 (8 * i.val)) ∨
    ∃ offset : Nat, offset + 8 ≤ c.extent ∧ offset % 8 = 0 ∧ a = c.node + BitVec.ofNat 64 offset

def Call.frameWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 8, a = c.descriptor + BitVec.ofNat 64 (8 * i.val)

def Call.initialWord (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Address :=
  mappedBytes (p.view s) c.input 8

def rawResult (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Address :=
  BitVec.ofNat 64 (Slot.lookup (slotTable c.geometry)
    (fun offset => mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8)
    (c.initialWord p s))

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
  stackFits : 64 ≤ c.stack.toNat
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
  initialRaw : c.raw = rawResult c p s
  tableWord : mappedBytes (p.view s) (c.node + 1328#64) 8 = BitVec.ofNat 64 c.geometry.start
  countWord : mappedBytes (p.view s) (c.node + 1336#64) 8 = Slot.countWord (slotTable c.geometry)
  profile : ∀ t, Stable p s t → Slot.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.leafText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  gateRead : ∀ t, Stable p s t → c.raw ≠ 0 →
    ReadAt (p.view t) t c.gateAddress (p.physical c.gateAddress) 4 (.Load .Data)
  gateUnmasked : ∀ t, Stable p s t → c.raw ≠ 0 →
    (transform_effective_address (.Virtaddr c.gateAddress) (.Load .Data)).run t =
      .ok (.Virtaddr c.gateAddress) t
  gateTarget : Sail.BitVec.access (c.base + 56#64) 0 = 0#1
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

def observed (base : Address) (i : Fin 28) (s : Machine) : Handle.RISCV64.Observation :=
  let pc := sitePC base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 25 => (s.regs.get? .x2).map fun p => (p + 56#64, 8)
    | 2 | 16 => (s.regs.get? .x2).map fun p => (p + 24#64, 8)
    | 3 | 22 => (s.regs.get? .x2).map fun p => (p + 32#64, 8)
    | 5 => (s.regs.get? .x10).map fun p => (p + 1328#64, 8)
    | 6 => (s.regs.get? .x2).map fun p => (p, 8)
    | 7 => (s.regs.get? .x10).map fun p => (p + 1336#64, 8)
    | 8 => (s.regs.get? .x2).map fun p => (p + 8#64, 8)
    | 10 => (s.regs.get? .x2).map fun p => (p + 16#64, 8)
    | 14 => (s.regs.get? .x2).map fun p => (p + 40#64, 8)
    | 18 => (s.regs.get? .x5).map fun p => (p + 4#64, 4)
    | 23 => (s.regs.get? .x5).map fun p => (p, 8)
    | _ => none⟩

def wrapperEvent (c : Call) (i : Fin 28) : Handle.RISCV64.Observation :=
  let pc := sitePC c.base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 25 => some (c.returnSlot, 8)
    | 2 | 16 => some (c.descriptor + 24#64, 8)
    | 3 | 22 => some (c.descriptor + 32#64, 8)
    | 5 => some (c.node + 1328#64, 8)
    | 6 => some (c.descriptor, 8)
    | 7 => some (c.node + 1336#64, 8)
    | 8 => some (c.descriptor + 8#64, 8)
    | 10 => some (c.descriptor + 16#64, 8)
    | 14 => some (c.temporary, 8)
    | 18 => some (c.gateAddress, 4)
    | 23 => some (c.output, 8)
    | _ => none⟩

def ClosedStep (c : Call) (p : Mapping) (i : Fin 28) (s t : Machine) : Prop :=
  observed c.base i s = wrapperEvent c i ∧
    ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites s writes) (applyPeerWrites t writes)

def leafCall (c : Call) : Slot.RISCV64.Call where
  base := c.leafPC
  state := c.node
  descriptor := c.descriptor
  input := c.input
  output := c.temporary
  stop := sequential c.base 13
  extent := c.extent
  table := slotTable c.geometry

def result (c : Call) (p : Mapping) (s : Machine) : Address :=
  BitVec.ofNat 64 (lookup c.geometry
    (fun offset => mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8)
    (c.initialWord p s))

def gateWord (c : Call) (p : Mapping) (s : Machine) : Address :=
  (mappedBytes (p.view s) c.gateAddress 4).signExtend 64

def gateSites (c : Call) (p : Mapping) (s : Machine) : List (Fin 28) :=
  [14,15] ++ (if c.raw = 0 then [] else
    [16,17,18,19,20] ++ if gateWord c p s = 1#64 then [] else [21])

end Libp2p.Peer.RISCV64
