import Models.OnSentRISCV64
import Requirements.ConnRISCV64Equal
import Reference.OnSent

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation granulesAt)
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (applyPeerWrites)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
abbrev Peer := Address × BitVec 8

structure Call where
  base : Address
  node : Address
  input : Address
  stack : Address
  returnPC : Address
  extent : Nat
  geometry : Conn.Geometry

def Call.frameBase (c : Call) : Address := c.stack - 64
def Call.frame (c : Call) : Region := ⟨c.frameBase, 64⟩
def Call.state (c : Call) : Region := ⟨c.node, c.extent⟩
def Call.arg (c : Call) : Region := ⟨c.input, eventBytes⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.lookupText (c : Call) : Region := ⟨conn c.base, Conn.RISCV64.executableExtent⟩
def Call.slotText (c : Call) : Region := ⟨Conn.RISCV64.leaf (conn c.base), Slot.RISCV64.executableExtent⟩
def Call.stackWord (c : Call) (offset : Nat) : Address := c.frameBase + BitVec.ofNat 64 offset
def Call.stateWord (c : Call) (offset : Nat) : Address := c.node + BitVec.ofNat 64 offset

def Call.lookup (c : Call) : Conn.RISCV64.Call :=
  ⟨conn c.base, c.node, c.input + 16, c.stackWord 48, c.stack - 32,
    sequential c.base 6, c.extent, c.geometry⟩

def Call.wordsAt (c : Call) (p : Mapping) (s : Machine) (offset : Nat) : Address :=
  mappedBytes (p.view s) (c.stateWord offset) 8

def Call.request (c : Call) (p : Mapping) (s : Machine) : Input :=
  ⟨c.geometry, ⟨mappedBytes (p.view s) (c.input + 16) 8, mappedBytes (p.view s) (c.input + 24) 8⟩⟩

def Call.change (c : Call) (p : Mapping) (s : Machine) : Option Change :=
  reference (c.request p s) (c.wordsAt p s)

def Call.frameWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 8, a = c.stackWord (8 * i.val)

def Call.readable (c : Call) (a : Address) : Prop :=
  c.frameWord a ∨ a = c.input + 16 ∨ a = c.input + 24 ∨
    ∃ offset, offset + 8 ≤ c.extent ∧ offset % 8 = 0 ∧ a = c.stateWord offset

def Call.writable (c : Call) (p : Mapping) (s : Machine) (a : Address) : Prop :=
  c.frameWord a ∨ ∃ update, c.change p s = some update ∧ a = c.stateWord update.address

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x13
  | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  geometry : Conn.Valid c.extent c.geometry
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.node
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  lookupValid : c.lookupText.Valid
  slotValid : c.slotText.Valid
  stateValid : c.state.Valid
  argValid : c.arg.Valid
  frameValid : c.frame.Valid
  stackFits : 64 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  lookupEven : c.lookup.base.toNat % 2 = 0
  slotEven : c.lookup.leafPC.toNat % 2 = 0
  lookupTarget : Sail.BitVec.access c.lookup.base 0 = 0#1
  slotTarget : Sail.BitVec.access c.lookup.leafPC 0 = 0#1
  resumeTarget : Sail.BitVec.access c.lookup.caller 0 = 0#1
  returnTarget : Sail.BitVec.access c.returnPC 0 = 0#1
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.lookupText.Contains c.returnPC ∧
    ¬ c.slotText.Contains c.returnPC
  stateAligned : c.node.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  tableWord : c.wordsAt p s 1296 = BitVec.ofNat 64 c.geometry.start
  countWord : c.wordsAt p s 1304 = Slot.countWord (Conn.slotTable c.geometry)
  wrapper : ImageMapped (p.view s) c.base
  lookupImage : Conn.RISCV64.ImageMapped (p.view s) c.lookup.base
  slotImage : Slot.RISCV64.ImageMapped (p.view s) c.lookup.leafPC
  profile : ∀ t, Stable p s t → Slot.RISCV64.Profile t
  wrapperProfile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.lookupText a n ∨ Span c.slotText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable p s a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable p s a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable p s a → ∀ i < 8,
    p.ordinary (p.physical a + BitVec.ofNat 64 i)
  frameInjective : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  stateInjective : ∀ a b, c.state.Contains a → c.state.Contains b → a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.frame c.state
  frameInput : physicalApart p c.frame c.arg
  frameText : physicalApart p c.frame c.text
  frameLookup : physicalApart p c.frame c.lookupText
  frameSlot : physicalApart p c.frame c.slotText
  stateInput : physicalApart p c.state c.arg
  stateText : physicalApart p c.state c.text
  stateLookup : physicalApart p c.state c.lookupText
  stateSlot : physicalApart p c.state c.slotText
  textLookup : physicalApart p c.text c.lookupText
  textSlot : physicalApart p c.text c.slotText
  lookupSlot : physicalApart p c.lookupText c.slotText

def Call.regions (c : Call) : List Region := [c.text, c.lookupText, c.slotText, c.frame, c.state, c.arg]

def PeerSafe (c : Call) (p : Mapping) (peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ reg ∈ c.regions, ∀ a, reg.Contains a → p.physical a ≠ peer

def observed (c : Call) (i : Fin 24) (s : Machine) : Observation :=
  let pc := sitePC c.base i
  let sp := s.regs.get? .x2
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 21 => sp.map fun a => (a + 24, 8)
    | 2 | 9 => sp.map fun a => (a, 8)
    | 3 | 10 => sp.map fun a => (a + 8, 8)
    | 7 => sp.map fun a => (a + 16, 8)
    | 12 | 17 => (s.regs.get? .x7).map fun a => (a + 144, 8)
    | 13 => (s.regs.get? .x11).map fun a => (a + 24, 8)
    | _ => none⟩

def expected (c : Call) (p : Mapping) (s : Machine) (i : Fin 24) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 21 => some (c.stackWord 56, 8)
    | 2 | 9 => some (c.stackWord 32, 8)
    | 3 | 10 => some (c.stackWord 40, 8)
    | 7 => some (c.stackWord 48, 8)
    | 12 | 17 => (c.change p s).map fun u => (c.stateWord u.address, 8)
    | 13 => some (c.input + 24, 8)
    | _ => none⟩

inductive Event where
  | wrapper (observation : Observation)
  | lookup (observation : Conn.RISCV64.Event)

def Event.exposed (c : Call) : Event → Observation
  | .wrapper e => e
  | .lookup e => e.exposed c.lookup

inductive Step (c : Call) : Event → Machine → Machine → Prop
  | wrapper {s t : Machine} (i : Fin 24) : s.regs.get? .PC ≠ some c.returnPC →
    fetchedStep c.base i s t → Step c (.wrapper (observed c i s)) s t
  | lookup : Conn.RISCV64.Step c.lookup e s t → s.regs.get? .PC ≠ some c.returnPC →
    Step c (.lookup e) s t

inductive Retires (c : Call) : List Event → Machine → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.returnPC) : Retires c [] s s
  | next : Step c e s t → Retires c es t u → Retires c (e :: es) s u

inductive ClosedRun (c : Call) (p : Mapping) : List Event → Machine → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.returnPC) : ClosedRun c p [] s s
  | next (step : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      Step c e (applyPeerWrites s writes) (applyPeerWrites t writes)) :
      ClosedRun c p es t u → ClosedRun c p (e :: es) s u

def setupPath : List (Fin 24) := [0, 1, 2, 3, 4, 5, 6]

def suffix (c : Call) (p : Mapping) (s : Machine) : List (Fin 24) :=
  ([7, 8] : List (Fin 24)) ++
    (match c.change p s with
      | none => ([20] : List (Fin 24))
      | some u =>
        ([9, 10, 11, 12, 13, 14] : List (Fin 24)) ++
        (if (c.request p s).event.count.toNat < (c.wordsAt p s u.address).toNat then [] else [15]) ++
        [16, 17, 18, 19]) ++ [21, 22, 23]

def fullTrace (c : Call) (p : Mapping) (s : Machine) : List Event :=
  (setupPath.map fun i => .wrapper (expected c p s i)) ++
  (Conn.RISCV64.trace c.lookup p s).map Event.lookup ++
  (suffix c p s).map (fun i => .wrapper (expected c p s i))

end Libp2p.OnSent.RISCV64
