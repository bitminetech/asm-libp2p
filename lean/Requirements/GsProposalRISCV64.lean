import Models.GsProposalRISCV64
import Models.RISCV64Placement
import Models.VarintLengthRISCV64
import Proofs.VarintLengthRISCV64Concurrency

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation granulesAt)
open VarintLength.RISCV64 (DecodeProfile OrdinaryWordWrite patchWord applyPeerWrites)

structure Call where
  base : Address
  config : Address
  input : Address
  output : Address
  stop : Address

def codeExtent : Nat := 112

def literal (c : Call) (v : Version) : Address :=
  c.base + BitVec.ofNat 64 (literalOffset + 16 * row v)

def v12 (p : Placement) (s : Machine) (c : Call) : Word :=
  mappedBytes (p.view s) (c.config + 640) 8

def v13 (p : Placement) (s : Machine) (c : Call) : Word :=
  mappedBytes (p.view s) (c.config + 688) 8

def index (p : Placement) (s : Machine) (c : Call) : Word :=
  mappedBytes (p.view s) c.input 8

def selected (p : Placement) (s : Machine) (c : Call) : Version :=
  select (v12 p s c) (v13 p s c) (index p s c)

def readSpan (c : Call) (a : Address) : Prop :=
  (⟨c.base, codeExtent⟩ : Region).Contains a ∨
    (⟨c.config, configExtent⟩ : Region).Contains a ∨ (⟨c.input, 8⟩ : Region).Contains a

def Protected (p : Placement) (c : Call) (addr : Address) : Prop :=
  (∃ a, readSpan c a ∧ p.physical a = addr) ∨
  ∃ j : Fin outputBytes, p.physical c.output + BitVec.ofNat 64 j.val = addr

def PeerSafe (p : Placement) (c : Call) (addr : Address) : Prop :=
  p.ordinary addr ∧ ¬ Protected p c addr

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def dataReads (c : Call) (a : Address) : Prop :=
  a = c.config + 640 ∨ a = c.config + 688 ∨ a = c.input ∨
    ∃ v, a = literal c v ∨ a = literal c v + 8

def dataWrites (c : Call) (a : Address) : Prop := a = c.output ∨ a = c.output + 8

def DataProfile (t : Machine) : Prop := ∃ status mode,
  t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
  t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t

structure Entry (p : Placement) (c : Call) (s : Machine) : Prop where
  loaded : ImageMapped (p.view s) c.base
  literals : ∀ v, mappedBytes (p.view s) (literal c v) 8 = (proposal v).1 ∧
    mappedBytes (p.view s) (literal c v + 8) 8 = (proposal v).2
  valid : Valid (v12 p s c) (v13 p s c)
  codeValid : (⟨c.base, codeExtent⟩ : Region).Valid
  configValid : (⟨c.config, configExtent⟩ : Region).Valid
  inputValid : (⟨c.input, 8⟩ : Region).Valid
  outputValid : (⟨c.output, outputBytes⟩ : Region).Valid
  aligned : c.base.toNat % 8 = 0 ∧ c.config.toNat % 8 = 0 ∧
    c.input.toNat % 8 = 0 ∧ c.output.toNat % 8 = 0
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  configArg : s.regs.get? .x10 = some c.config
  inputArg : s.regs.get? .x11 = some c.input
  outputArg : s.regs.get? .x12 = some c.output
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some c.stop
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnExecutable : p.executable c.stop
  returnOutside : ∀ i : Fin 18, sitePC c.base i ≠ c.stop
  decodeProfile : ∀ t, Stable p s t → DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n →
      ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  dataProfile : ∀ t, Stable p s t → DataProfile t
  read : ∀ t, Stable p s t → ∀ a, dataReads c a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, dataReads c a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  write : ∀ t, Stable p s t → ∀ a, dataWrites c a →
    OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ j < outputBytes, p.physical (c.output + BitVec.ofNat 64 j) =
    p.physical c.output + BitVec.ofNat 64 j
  ordinaryOutput : ∀ j < outputBytes, p.ordinary (p.physical c.output + BitVec.ofNat 64 j)
  separateOutput : ∀ a, readSpan c a → ∀ j < outputBytes,
    p.physical a ≠ p.physical c.output + BitVec.ofNat 64 j

def path : List (Fin 18) := List.finRange 18

def slotAccess (c : Call) (v : Version) (i : Fin 18) : Option (Bool × Address × Nat) :=
  match i.val with
  | 0 => some (false, c.config + 640, 8)
  | 1 => some (false, c.config + 688, 8)
  | 2 => some (false, c.input, 8)
  | 12 => some (false, literal c v, 8)
  | 13 => some (false, literal c v + 8, 8)
  | 14 => some (true, c.output, 8)
  | 15 => some (true, c.output + 8, 8)
  | _ => none

def observation (c : Call) (i : Fin 18) (s : Machine) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 0 => (s.regs.get? .x10).map fun a => (false, a + 640, 8)
    | 1 => (s.regs.get? .x10).map fun a => (false, a + 688, 8)
    | 2 => (s.regs.get? .x11).map fun a => (false, a, 8)
    | 12 => (s.regs.get? .x6).map fun a => (false, a, 8)
    | 13 => (s.regs.get? .x6).map fun a => (false, a + 8, 8)
    | 14 => (s.regs.get? .x12).map fun a => (true, a, 8)
    | 15 => (s.regs.get? .x12).map fun a => (true, a + 8, 8)
    | _ => none⟩

def publicTrace (c : Call) (v : Version) : List Observation :=
  path.map fun i => ⟨sitePC c.base i, granulesAt (sitePC c.base i) (siteAt i).encoding, slotAccess c v i⟩

def referenceMemory (p : Placement) (s : Machine) (c : Call) :=
  let words := proposal (selected p s c)
  (patchWord (patchWord s (p.physical c.output) words.1) (p.physical (c.output + 8)) words.2).mem

structure Step (c : Call) (event : Observation) (s t : Machine) : Prop where
  site : ∃ i : Fin 18, s.regs.get? .PC ≠ some c.stop ∧ fetchedStep c.base i s t ∧
    event = observation c i s

inductive Retires (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Retires c s [] s
  | next {s t u events event} (step : Step c event s t) (rest : Retires c t events u) :
      Retires c s (event :: events) u

inductive Closed (p : Placement) (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Closed p c s [] s
  | next {s t u events event}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe p c w.1) →
        Step c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : Closed p c t events u) : Closed p c s (event :: events) u

inductive Interleaves (p : Placement) (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Interleaves p c s [] s
  | cpu {s t u event events} (step : Step c event s t) (rest : Interleaves p c t events u) :
      Interleaves p c s (event :: events) u
  | peer {s t eventList} (a : Address) (b : BitVec 8) (valid : PeerSafe p c a)
      (rest : Interleaves p c (VarintLength.RISCV64.patchByte s a b) eventList t) :
      Interleaves p c s eventList t

end Libp2p.GsProposal.RISCV64
