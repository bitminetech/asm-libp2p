import Models.PromiseDropPeerRISCV64
import Reference.PromiseDropPeer
import Requirements.QEventRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.PromiseDropPeer.RISCV64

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
  stateBase : Address
  query : Address
  bytes : Nat
  offset : Nat
  key : Address
  original : Address → Address

def address (p : Address) (i : Nat) := p + BitVec.ofNat 64 i
def Call.state (c : Call) : Region := ⟨c.stateBase,c.bytes⟩
def Call.arg (c : Call) : Region := ⟨c.query,8⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC,2⟩
def Call.table (c : Call) : Address := address c.stateBase c.offset
def Call.header (c : Call) : Address := address c.stateBase headerOffset
def Call.writable (c : Call) (a : Address) : Prop := ∃ i < capacity, a = record c.table i
def Call.readable (c : Call) (a : Address) : Prop :=
  c.writable a ∨ a = c.query ∨ a = c.header

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x13 | .x14 | .x15 => true
  | _ => false

structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  geometry : Geometry c.stateBase c.query c.bytes c.offset
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.stateBase
  inputArg : s.regs.get? .x11 = some c.query
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  stackAligned : c.stack.toNat % 16 = 0
  textEven : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  returnAway : ¬ c.text.Contains c.returnPC
  headerWord : mappedBytes (p.view s) c.header 8 = BitVec.ofNat 64 c.offset
  queryWord : mappedBytes (p.view s) c.query 8 = c.key
  original : ∀ a, c.writable a → mappedBytes (p.view s) a 8 = c.original a
  wrapper : ImageMapped (p.view s) c.base
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) → Span c.text a n →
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
  injectiveState : ∀ a b, c.state.Contains a → c.state.Contains b → a ≠ b → p.physical a ≠ p.physical b
  stateText : physicalApart p c.state c.text
  stateInput : physicalApart p c.state c.arg
  stateReturn : physicalApart p c.state c.returnText
  ordinaryReads : ∀ a, c.readable a → ∀ j < 8, p.ordinary (p.physical (address a j))

def Call.regions (c : Call) : List Region := [c.text,c.returnText,c.state,c.arg]

def PeerSafe (c : Call) (p : Mapping) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ r ∈ c.regions, ∀ observed, r.Contains observed → p.physical observed ≠ a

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
  | wrapper {s t : Machine} (index : Fin 12)
      (atSite : s.regs.get? .PC = some (sitePC base index))
      (fetched : (fetch ()).run s = .ok (QEvent.RISCV64.Encoding.fetchResult (siteAt index).encoding) s)
      (decoded : (siteAt index).encoding.decode.run s = .ok (siteAt index).instr s)
      (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s = .ok true t) :
      Step base s t (observed base (siteAt index) s)
inductive Retires (base : Address) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : Retires base [] s s
  | next : Step base s t event → Retires base rest t u → Retires base (event :: rest) s u

def event (c : Call) (i : Fin 12) (data : Option (Bool × Address × Nat) := none) : Observation :=
  let pc := sitePC c.base i
  ⟨pc,granulesAt pc (siteAt i).encoding,data⟩

def rowTrace (c : Call) (cursor : Address) (hit : Bool) : List Observation :=
  [event c 5 (some (false,cursor,8)), event c 6] ++
    (if hit then [event c 7 (some (true,cursor,8))] else []) ++
    [event c 8,event c 9,event c 10]

def scanTrace (c : Call) (cursor : Address) : Nat → List Observation
  | 0 => [event c 11]
  | k+1 => rowTrace c cursor (c.original cursor == c.key) ++ scanTrace c (cursor + 56) k

def prefixTrace (c : Call) : List Observation :=
  [event c 0 (some (false,c.query,8)),event c 1 (some (false,c.header,8)),
   event c 2,event c 3,event c 4]

def fullTrace (c : Call) := prefixTrace c ++ scanTrace c c.table capacity

def sweep (c : Call) (p : Mapping) (cursor : Address) : Nat → Machine → Machine
  | 0, m => m
  | k+1, m => sweep c p (cursor + 56) k
      (if c.original cursor = c.key then patchWord m (p.physical cursor) vacant else m)

end Libp2p.PromiseDropPeer.RISCV64
