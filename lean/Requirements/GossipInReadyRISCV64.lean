import Models.GossipInReadyRISCV64
import Reference.GossipInReady
import Requirements.StreamIndexRISCV64Equal
import Requirements.PeerAtRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine Observation Site granulesAt)
open VarintLength.RISCV64 (applyPeerWrites patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  stack : Address
  returnPC : Address
  request : Input

def Call.frameBase (c : Call) : Address := c.stack - 48
def Call.frame (c : Call) : Region := ⟨c.frameBase, 48⟩
def Call.state (c : Call) : Region := ⟨c.request.state, c.request.bytes⟩
def Call.arg (c : Call) : Region := ⟨c.request.query, 8⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.streamText (c : Call) : Region := ⟨streamEntry c.base, StreamIndex.RISCV64.executableExtent⟩
def Call.peerText (c : Call) : Region := ⟨peerEntry c.base, PeerAt.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩
def Call.slot (c : Call) (n : Nat) : Address := address c.frameBase (8 * n)

def Call.slotWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 6, a = c.slot i

def Call.streamField (c : Call) := address c.request.state (c.request.streamOffset.toNat + streamPeerField)

def Call.writable (c : Call) (a : Address) : Prop :=
  c.slotWord a ∨ a = c.request.flagsAddress ∨ a = c.request.inboundAddress

def Call.readable (c : Call) (a : Address) : Prop :=
  c.writable a ∨ a = c.request.query ∨ a = c.streamField ∨
  a = address c.request.state StreamIndex.streamOffsetField ∨
  a = address c.request.state PeerAt.peerOffsetField

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x10 | .x11 | .x12 | .x13 => true
  | _ => false

structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  geometry : c.request.Geometry
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.request.state
  inputArg : s.regs.get? .x11 = some c.request.query
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  streamValid : c.streamText.Valid
  peerValid : c.peerText.Valid
  frameValid : c.frame.Valid
  stackFits : 48 ≤ c.stack.toNat
  stackAligned : c.stack.toNat % 16 = 0
  textEven : c.base.toNat % 2 = 0
  streamEven : (streamEntry c.base).toNat % 2 = 0
  peerEven : (peerEntry c.base).toNat % 2 = 0
  streamTarget : Sail.BitVec.access (streamEntry c.base) 0 = 0#1
  peerTarget : Sail.BitVec.access (peerEntry c.base) 0 = 0#1
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  streamExec : p.executable (streamResume c.base)
  peerExec : p.executable (peerResume c.base)
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.streamText.Contains c.returnPC ∧ ¬ c.peerText.Contains c.returnPC
  stateReadable : ∀ i < c.request.bytes, p.readable (address c.request.state i)
  stateWord : ∀ offset, offset + 8 ≤ c.request.bytes →
    mappedBytes (p.view s) (address c.request.state offset) 8 =
      c.request.read (address c.request.state offset)
  queryWord : ∀ offset, offset + 8 ≤ 8 →
    mappedBytes (p.view s) (address c.request.query offset) 8 =
      c.request.read (address c.request.query offset)
  wrapper : ImageMapped (p.view s) c.base
  streamImage : StreamIndex.RISCV64.ImageMapped (p.view s) (streamEntry c.base)
  peerImage : PeerAt.RISCV64.ImageMapped (p.view s) (peerEntry c.base)
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  multiply : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.streamText a n ∨ Span c.peerText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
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
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (address (p.physical a) i)
  injectiveFrame : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  injectiveState : ∀ a b, c.state.Contains a → c.state.Contains b → a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.frame c.state
  frameInput : physicalApart p c.frame c.arg
  frameText : physicalApart p c.frame c.text
  frameStream : physicalApart p c.frame c.streamText
  framePeer : physicalApart p c.frame c.peerText
  frameReturn : physicalApart p c.frame c.returnText
  stateText : physicalApart p c.state c.text
  stateStream : physicalApart p c.state c.streamText
  statePeer : physicalApart p c.state c.peerText
  stateInput : physicalApart p c.state c.arg
  stateReturn : physicalApart p c.state c.returnText
  textStream : physicalApart p c.text c.streamText
  textPeer : physicalApart p c.text c.peerText

  streamPeer : physicalApart p c.streamText c.peerText

def Call.streamCall (c : Call) : StreamIndex.RISCV64.Call :=
  ⟨streamEntry c.base, c.request.state, c.request.query, c.slot 3, streamResume c.base, c.request.bytes⟩

def Call.peerCall (c : Call) : PeerAt.RISCV64.Call :=
  ⟨peerEntry c.base, c.request.state, c.slot 4, c.slot 5, peerResume c.base, c.request.bytes⟩

def Call.regions (c : Call) : List Region :=
  [c.text, c.streamText, c.peerText, c.returnText, c.frame, c.state, c.arg]

def PeerSafe (c : Call) (p : Mapping) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ r ∈ c.regions, ∀ observed, r.Contains observed → p.physical observed ≠ a

def streamEvent (base : Address) (o : StreamIndex.RISCV64.Observation) : Observation :=
  ⟨o.pc, o.granules, o.data.map fun (a,n) => (o.pc == streamEntry base + 32, a, n)⟩

def peerEvent (base : Address) (o : PeerAt.RISCV64.Observation) : Observation :=
  ⟨o.pc, o.granules, o.data.map fun (a,n) => (o.pc == peerEntry base + 16, a, n)⟩

def wrapperEvent (c : Call) (i : Fin 27) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => some (true, c.slot 0, 8)
    | 2 => some (true, c.slot 1, 8)
    | 3 => some (true, c.slot 2, 8)
    | 6 | 16 => some (false, c.slot 1, 8)
    | 7 => some (false, c.slot 2, 8)
    | 8 => some (false, c.request.query, 8)
    | 10 => some (false, c.streamField, 8)
    | 11 => some (true, c.slot 4, 8)
    | 15 => some (false, c.slot 5, 8)
    | 18 => some (false, c.slot 3, 8)
    | 19 => some (true, c.request.inboundAddress, 8)
    | 20 => some (false, c.request.flagsAddress, 8)
    | 22 => some (true, c.request.flagsAddress, 8)
    | 24 => some (false, c.slot 0, 8)
    | _ => none⟩

def fullTrace (c : Call) : List Observation :=
  [0,1,2,3,4,5].map (wrapperEvent c) ++ (StreamIndex.RISCV64.trace c.streamCall).map (streamEvent c.base) ++
  [6,7,8,9,10,11,12,13,14].map (wrapperEvent c) ++ (PeerAt.RISCV64.trace c.peerCall).map (peerEvent c.base) ++
  [15,16,17,18,19,20,21,22,23,24,25,26].map (wrapperEvent c)

def regValue (s : Machine) : regidx → Option Address
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | _ => none

def observed (base : Address) (site : Site) (s : Machine) : Observation :=
  let pc := address base site.offset
  ⟨pc, granulesAt pc site.encoding, match site.scalar with
    | .LOAD (disp, src, _, _, width) =>
        (regValue s src).map fun a => (false, a + sign_extend (m := 64) disp, width)
    | .STORE (disp, _, src, width) =>
        (regValue s src).map fun a => (true, a + sign_extend (m := 64) disp, width)
    | _ => none⟩

inductive Step (base : Address) : Machine → Machine → Observation → Prop
  | wrapper {s t : Machine} (index : Fin 27)
      (atSite : s.regs.get? .PC = some (sitePC base index))
      (fetched : (fetch ()).run s = .ok (QEvent.RISCV64.Encoding.fetchResult (siteAt index).encoding) s)
      (decoded : (siteAt index).encoding.decode.run s = .ok (siteAt index).instr s)
      (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s = .ok true t) :
      Step base s t (observed base (siteAt index) s)
  | stream {s t : Machine} {o : StreamIndex.RISCV64.Observation}
      (step : StreamIndex.RISCV64.Step (streamEntry base) (streamResume base) o s t) :
      Step base s t (streamEvent base o)
  | peer {s t : Machine} {o : PeerAt.RISCV64.Observation}
      (step : PeerAt.RISCV64.Step (peerEntry base) (peerResume base) o s t) :
      Step base s t (peerEvent base o)

inductive Retires (base : Address) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : Retires base [] s s
  | next : Step base s t event → Retires base rest t u → Retires base (event :: rest) s u

-- Ordered saves and nested result slots of the six-word frame.
def savedValue (c : Call) (i : Nat) : Address :=
  match i with
  | 0 => c.returnPC
  | 1 => c.request.state
  | 2 => c.request.query
  | 3 => c.request.streamIndex
  | 4 => c.request.peerIndex
  | _ => BitVec.ofNat 64 c.request.peerOffset

def stage (c : Call) (p : Mapping) (s : Machine) : Nat → Machine
  | 0 => s
  | i + 1 => patchWord (stage c p s i) (p.physical (c.slot i)) (savedValue c i)

def referenceMemory (c : Call) (p : Mapping) (s : Machine) : Machine :=
  c.request.updates.foldl (fun m (a,v) => patchWord m (p.physical a) v) (stage c p s 6)

def OutsideFrame (c : Call) (p : Mapping) (a : Address) : Prop :=
  ∀ b, c.frame.Contains b → p.physical b ≠ a

end Libp2p.GossipInReady.RISCV64
