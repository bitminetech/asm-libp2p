import Models.OnAppScoreRISCV64
import Reference.OnAppScore
import Requirements.PeerRISCV64Equal

noncomputable section
namespace Libp2p.OnAppScore.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (OrdinaryWordWrite applyPeerWrites)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
abbrev r (i : BitVec 5) : regidx := .Regidx i

structure Call where
  base : Address
  node : Address
  input : Address
  sp : Address
  caller : Address
  extent : Nat
  geometry : Peer.Geometry

def Call.frame (c : Call) : Address := c.sp - 32#64
def Call.stack (c : Call) : Region := ⟨c.sp - 96#64, 96⟩
def Call.state (c : Call) : Region := ⟨c.node, c.extent⟩
def Call.payload (c : Call) : Region := ⟨c.input, 16⟩
def Call.text (c : Call) : Region := ⟨c.base, 44⟩
def Call.peerText (c : Call) : Region := ⟨leaf c.base, Peer.RISCV64.executableExtent⟩
def Call.slotText (c : Call) : Region := ⟨Peer.RISCV64.leaf (leaf c.base), Slot.RISCV64.executableExtent⟩
def Call.out (c : Call) : Address := c.frame + 16
def Call.resume (c : Call) : Address := sequential c.base 5
def Call.loans (c : Call) : List Region := [c.text,c.peerText,c.slotText,c.stack,c.state,c.payload]

def Call.handle (c : Call) (p : Mapping) (s : Machine) : Address :=
  mappedBytes (p.view s) c.input 8
def Call.bits (c : Call) (p : Mapping) (s : Machine) : Address :=
  mappedBytes (p.view s) (c.input + 8#64) 8
def Call.header (c : Call) (p : Mapping) (s : Machine) (off : Nat) : Address :=
  mappedBytes (p.view s) (c.node + BitVec.ofNat 64 off) 8
def Call.score (c : Call) (p : Mapping) (s : Machine) : Address :=
  BitVec.ofNat 64 (Peer.lookup c.geometry (c.header p s) (c.handle p s))
def Call.scoreAddress (c : Call) (p : Mapping) (s : Machine) : Address :=
  c.node + c.score p s + 120#64

def volatile (r : Register) : Bool := decide (r = .x7) || Peer.RISCV64.volatile r
structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.readable (c : Call) (a : Address) : Prop :=
  (∃ i : Fin 12, a = c.stack.base + BitVec.ofNat 64 (8 * i.val)) ∨
  a = c.input ∨ a = c.input + 8#64 ∨
  ∃ off, off + 8 ≤ c.extent ∧ off % 8 = 0 ∧ a = c.node + BitVec.ofNat 64 off

def Call.frameWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 12, a = c.stack.base + BitVec.ofNat 64 (8 * i.val)

def Call.writable (c : Call) (p : Mapping) (s : Machine) (a : Address) : Prop :=
  c.frameWord a ∨ c.score p s ≠ 0 ∧ a = c.scoreAddress p s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.node
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.sp
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  peerValid : c.peerText.Valid
  slotValid : c.slotText.Valid
  stateValid : c.state.Valid
  payloadValid : c.payload.Valid
  stackValid : c.stack.Valid
  stackFits : 96 ≤ c.sp.toNat
  textEven : c.base.toNat % 2 = 0
  peerEven : (leaf c.base).toNat % 2 = 0
  peerTarget : Sail.BitVec.access (leaf c.base) 0 = 0#1
  slotEven : (Peer.RISCV64.leaf (leaf c.base)).toNat % 2 = 0
  slotTarget : Sail.BitVec.access (Peer.RISCV64.leaf (leaf c.base)) 0 = 0#1
  resumeTarget : Sail.BitVec.access c.resume 0 = 0#1
  peerGate : Sail.BitVec.access (leaf c.base + 56#64) 0 = 0#1
  missTarget : Sail.BitVec.access (sitePC c.base 13) 0 = 0#1
  callerTarget : Sail.BitVec.access c.caller 0 = 0#1
  callerAway : ¬ c.text.Contains c.caller ∧ ¬ c.peerText.Contains c.caller ∧ ¬ c.slotText.Contains c.caller
  stateAligned : c.node.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.sp.toNat % 16 = 0
  geometry : Peer.Valid c.extent c.geometry
  tableWord : c.header p s 1328 = BitVec.ofNat 64 c.geometry.start
  countWord : c.header p s 1336 = Slot.countWord (Peer.slotTable c.geometry)
  profile : ∀ t, Stable p s t → Slot.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.peerText a n ∨ Span c.slotText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  gateRead : ∀ t, Stable p s t → ∀ off, off + 4 ≤ c.extent → off % 4 = 0 →
    ReadAt (p.view t) t (c.node + BitVec.ofNat 64 off) (p.physical (c.node + BitVec.ofNat 64 off)) 4 (.Load .Data)
  gateUnmasked : ∀ t, Stable p s t → ∀ off, off + 4 ≤ c.extent → off % 4 = 0 →
    (transform_effective_address (.Virtaddr (c.node + BitVec.ofNat 64 off)) (.Load .Data)).run t =
      .ok (.Virtaddr (c.node + BitVec.ofNat 64 off)) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable p s a → OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable p s a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable p s a → ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i)
  stackInjective : ∀ a b, c.stack.Contains a → c.stack.Contains b → a ≠ b → p.physical a ≠ p.physical b
  stateInjective : ∀ a b, c.state.Contains a → c.state.Contains b → a ≠ b → p.physical a ≠ p.physical b
  stackState : physicalApart p c.stack c.state
  stackPayload : physicalApart p c.stack c.payload
  stackText : physicalApart p c.stack c.text
  stackPeer : physicalApart p c.stack c.peerText
  stackSlot : physicalApart p c.stack c.slotText
  statePayload : physicalApart p c.state c.payload
  stateText : physicalApart p c.state c.text
  statePeer : physicalApart p c.state c.peerText
  stateSlot : physicalApart p c.state c.slotText
  textPeer : physicalApart p c.text c.peerText
  textSlot : physicalApart p c.text c.slotText
  peerSlot : physicalApart p c.peerText c.slotText

structure Loaded (c : Call) (p : Mapping) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  peer : Peer.RISCV64.ImageMapped (p.view s) (leaf c.base)
  slot : Slot.RISCV64.ImageMapped (p.view s) (Peer.RISCV64.leaf (leaf c.base))

abbrev PeerWrite := Address × BitVec 8

def PeerSafe (c : Call) (p : Mapping) (peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ region ∈ c.loans, ∀ addr, region.Contains addr → p.physical addr ≠ peer

def observed (base : Address) (i : Fin 17) (s : Machine) : Observation :=
  let pc := sitePC base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 14 => (s.regs.get? .x2).map fun p => (p + 24#64, 8)
    | 2 | 8 => (s.regs.get? .x2).map fun p => (p, 8)
    | 3 | 9 => (s.regs.get? .x2).map fun p => (p + 8#64, 8)
    | 6 => (s.regs.get? .x2).map fun p => (p + 16#64, 8)
    | 10 => (s.regs.get? .x7).map fun p => (p + 8#64, 8)
    | 12 => (s.regs.get? .x6).map fun p => (p + 120#64, 8)
    | _ => none⟩

def wrapperEvent (c : Call) (p : Mapping) (s : Machine) (i : Fin 17) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, Handle.RISCV64.granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 | 14 => some (c.frame + 24#64, 8)
    | 2 | 8 => some (c.frame, 8)
    | 3 | 9 => some (c.frame + 8#64, 8)
    | 6 => some (c.out, 8)
    | 10 => some (c.input + 8#64, 8)
    | 12 => some (c.scoreAddress p s, 8)
    | _ => none⟩

def ClosedStep (c : Call) (p : Mapping) (s : Machine) (i : Fin 17) (t u : Machine) : Prop :=
  observed c.base i t = wrapperEvent c p s i ∧
    ∀ writes : List PeerWrite, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites t writes) (applyPeerWrites u writes)

end Libp2p.OnAppScore.RISCV64
