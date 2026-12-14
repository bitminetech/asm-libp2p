import Models.QEvDropRISCV64
import Requirements.CopyRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation granulesAt)
open VarintLength.RISCV64 (applyPeerWrites)

structure Call where
  base : Address
  events : Address
  input : Address
  stack : Address
  returnPC : Address
  records : Events
  accepted : Nat

def Call.frameBase (c : Call) : Address := c.stack - 80
def Call.frame (c : Call) : Region := ⟨c.frameBase, 80⟩
def Call.state (c : Call) : Region := ⟨c.events, partOffset + capacity⟩
def Call.arg (c : Call) : Region := ⟨c.input, 8⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨callee c.base, Copy.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩
def Call.slot (c : Call) (n : Nat) : Address := c.frameBase + BitVec.ofNat 64 n
def Call.queue (c : Call) (n : Nat) : Address := c.events + BitVec.ofNat 64 n
def Call.regions (c : Call) : List Region := [c.text, c.leafText, c.returnText, c.frame, c.state, c.arg]

def Call.readable (c : Call) (a : Address) : Prop :=
  a = c.input ∨ a = c.queue 16 ∨ a = c.slot 72 ∨ Span c.state a 8

def Call.writable (c : Call) (a : Address) : Prop :=
  a = c.queue 16 ∨ a = c.slot 72 ∨ ∃ i : Fin 6, a = c.slot (8 * i.val)

def scanHeaders (m : LinuxMapping) (c : Call) (cursor : Nat) : Events → Prop
  | [] => True
  | record :: rest =>
    mappedBytes m (c.queue (partOffset + cursor)) 8 = BitVec.ofNat 64 record.length ∧
    scanHeaders m c (cursor + record.length) rest

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12
  | .x13 | .x14 | .x15 | .x16 | .x17 | .x28 | .x29 | .x30 => true
  | _ => false

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  valid : accepts c.records
  acceptedFits : c.accepted < 2^64
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.events
  countArg : s.regs.get? .x11 = some c.input
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  leafValid : c.leafText.Valid
  stateValid : c.state.Valid
  inputValid : c.arg.Valid
  frameValid : c.frame.Valid
  stateFits : c.events.toNat + partOffset + capacity < 2^64
  stackFits : 80 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  leafEven : (callee c.base).toNat % 2 = 0
  leafTarget : Sail.BitVec.access (callee c.base) 0 = 0#1
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  resumeExecutable : p.executable (resume c.base)
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.leafText.Contains c.returnPC
  stateAligned : c.events.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  ordinaryInput : ∀ a, c.arg.Contains a → p.ordinary (p.physical a)
  stackAligned : c.stack.toNat % 16 = 0
  mappedState : ∀ a, c.state.Contains a → p.readable a
  mappedFrame : ∀ a, c.frame.Contains a → p.readable a
  acceptedWord : mappedBytes (p.view s) c.input 8 = BitVec.ofNat 64 c.accepted
  sizeWord : mappedBytes (p.view s) (c.queue 0) 8 = BitVec.ofNat 64 (partOffset + capacity)
  offsetWord : mappedBytes (p.view s) (c.queue 8) 8 = BitVec.ofNat 64 partOffset
  countWord : mappedBytes (p.view s) (c.queue 16) 8 = BitVec.ofNat 64 (byteCount c.records)
  headers : scanHeaders (p.view s) c 0 c.records
  bytesMatch : ∀ i : Fin (encoded c.records).length,
    (p.view s).byteAt (c.queue (partOffset + i.val)) = (encoded c.records)[i.val].toBitVec
  wrapper : ImageMapped (p.view s) c.base
  leafCode : Copy.RISCV64.InvocationCode p (callee c.base) s
  leafGrants : ∀ t, Stable p s t → Copy.RISCV64.Boundary p t (callee c.base)
    [⟨c.slot 0, 48⟩, ⟨c.slot 48, 0⟩, c.state] c.state
  isolatedState : Copy.RISCV64.IsolatedWrites p c.state
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  unmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i)
  isolatedFrame : Copy.RISCV64.IsolatedWrites p c.frame
  frameState : physicalApart p c.frame c.state
  frameInput : physicalApart p c.frame c.arg
  frameText : physicalApart p c.frame c.text
  frameLeaf : physicalApart p c.frame c.leafText
  frameReturn : physicalApart p c.frame c.returnText
  stateText : physicalApart p c.state c.text
  stateLeaf : physicalApart p c.state c.leafText
  stateInput : physicalApart p c.state c.arg
  stateReturn : physicalApart p c.state c.returnText
  textLeaf : physicalApart p c.text c.leafText
  textApart : ∀ a, c.text.Contains a → ¬ c.leafText.Contains a

def PeerSafe (c : Call) (p : Placement) (address : Address) : Prop :=
  p.ordinary address ∧ ∀ r ∈ c.regions, ∀ a, r.Contains a → p.physical a ≠ address

def wrapperEvent (c : Call) (i : Fin 33) (access : Option (Bool × Address × Nat) := none) :
    Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding, access⟩

def observed (c : Call) (i : Fin 33) (s : Machine) : Observation :=
  let sp := s.regs.get? .x2
  let queue := s.regs.get? .x10
  wrapperEvent c i (match i.val with
    | 1 => sp.map fun a => (true, a + 72, 8)
    | 2 => (s.regs.get? .x11).map fun a => (false, a, 8)
    | 3 => queue.map fun a => (false, a + 16, 8)
    | 9 => (s.regs.get? .x5).map fun a => (false, a, 8)
    | 14 => queue.map fun a => (true, a + 16, 8)
    | 18 => sp.map fun a => (true, a, 8)
    | 19 => sp.map fun a => (true, a + 8, 8)
    | 22 => sp.map fun a => (true, a + 16, 8)
    | 23 => sp.map fun a => (true, a + 24, 8)
    | 25 => sp.map fun a => (true, a + 32, 8)
    | 26 => sp.map fun a => (true, a + 40, 8)
    | 30 => sp.map fun a => (false, a + 72, 8)
    | _ => none)

def setupTrace (c : Call) : List Observation :=
  [wrapperEvent c 0, wrapperEvent c 1 (some (true, c.slot 72, 8)),
    wrapperEvent c 2 (some (false, c.input, 8)), wrapperEvent c 3 (some (false, c.queue 16, 8)),
    wrapperEvent c 4, wrapperEvent c 5]

def scanTrace (c : Call) (cursor : Nat) : Events → Nat → List Observation
  | _, 0 => [wrapperEvent c 6]
  | [], _ + 1 => [wrapperEvent c 6, wrapperEvent c 7]
  | record :: rest, n + 1 => [wrapperEvent c 6, wrapperEvent c 7, wrapperEvent c 8,
      wrapperEvent c 9 (some (false, c.queue (partOffset + cursor), 8)),
      wrapperEvent c 10, wrapperEvent c 11, wrapperEvent c 12] ++
      scanTrace c (cursor + record.length) rest n

def prepareTrace (c : Call) : List Observation :=
  (List.range 17).map fun offset =>
    let i : Fin 33 := Fin.ofNat 33 (offset + 13)
    wrapperEvent c i (match i.val with
      | 14 => some (true, c.queue 16, 8)
      | 18 => some (true, c.slot 0, 8)
      | 19 => some (true, c.slot 8, 8)
      | 22 => some (true, c.slot 16, 8)
      | 23 => some (true, c.slot 24, 8)
      | 25 => some (true, c.slot 32, 8)
      | 26 => some (true, c.slot 40, 8)
      | _ => none)

def returnTrace (c : Call) : List Observation :=
  [wrapperEvent c 30 (some (false, c.slot 72, 8)), wrapperEvent c 31, wrapperEvent c 32]

def wordJob (c : Call) : Copy.WordJob :=
  let job := copyJob c.records c.accepted
  ⟨BitVec.ofNat 64 job.mode, BitVec.ofNat 64 job.sourceExtent, BitVec.ofNat 64 job.stateExtent,
    BitVec.ofNat 64 job.sourceOffset, BitVec.ofNat 64 job.destinationOffset, BitVec.ofNat 64 job.count⟩

def leafPlan (c : Call) : Nat × Option (Address × Address × Address) :=
  (0, some (c.queue (partOffset + removed c.records c.accepted), c.queue partOffset,
    BitVec.ofNat 64 (byteCount (remaining c.records c.accepted))))

def copySites (c : Call) : List Copy.RISCV64.Index :=
  Copy.RISCV64.callTracePlan (wordJob c) (leafPlan c)

def copyAccesses (c : Call) : List Copy.RISCV64.DataAccess :=
  Copy.RISCV64.callAccessPlan (wordJob c) (c.slot 0) (leafPlan c)

abbrev Event := Sum Observation Copy.RISCV64.Event

inductive Step (c : Call) : Machine → Machine → Event → Prop
  | wrapper {s t} (i : Fin 33) : fetchedStep c.base i s t →
      Step c s t (.inl (observed c i s))
  | copy {s t} (i : Copy.RISCV64.Index) :
      Copy.RISCV64.Fetched (callee c.base) i s t →
      Step c s t (.inr (Copy.RISCV64.observation (callee c.base) i s))

inductive Retires (c : Call) : List Event → Machine → Machine → Prop
  | done : Retires c [] s s
  | next : Step c s t event → Retires c tail t u → Retires c (event :: tail) s u

abbrev Peer := Address × BitVec 8

inductive Interleaves (c : Call) : Machine → List Event → List (List Peer) → Machine → Prop
  | done (s : Machine) (tail : List Peer) : Interleaves c s [] [tail] (applyPeerWrites s tail)
  | cpu : Step c (applyPeerWrites s batch) t e → Interleaves c t trace slots u →
      Interleaves c s (e :: trace) (batch :: slots) u

def middleTrace (c : Call) (trace : List Copy.RISCV64.Event) : Prop :=
  trace.map Prod.fst = (copySites c).map (Copy.RISCV64.sitePC (callee c.base)) ∧
    trace.flatMap Prod.snd = copyAccesses c

def trace (c : Call) (middle : List Copy.RISCV64.Event) : List Event :=
  ((setupTrace c ++ scanTrace c 0 c.records c.accepted ++ prepareTrace c).map Sum.inl) ++
    middle.map Sum.inr ++ (returnTrace c).map Sum.inl

def referenceMatch (c : Call) (p : Placement) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some 0 ∧ ∀ address < 2^64,
    ¬ c.frame.Contains (BitVec.ofNat 64 address) →
    Copy.RISCV64.memoryView p t address =
      resultMemory (Copy.RISCV64.memoryView p s) c.events.toNat c.records c.accepted address

def ABI (c : Call) (s t : Machine) : Prop :=
  t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x2 = some c.stack ∧
    t.regs.get? .x1 = some c.returnPC ∧
    ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def accessAllowed (c : Call) (p : Placement) (access : Copy.RISCV64.DataAccess) : Prop :=
  Span c.frame access.address access.width ∨
    (if access.write then
      Span ⟨c.queue 16, 8⟩ access.address access.width ∨
        Span ⟨c.queue partOffset, byteCount (remaining c.records c.accepted)⟩ access.address access.width
     else Span c.arg access.address access.width ∨ Span c.state access.address access.width) ∧
    ∀ i < access.width, p.ordinary (p.physical (access.address + BitVec.ofNat 64 i))

end Libp2p.QEvDrop.RISCV64
