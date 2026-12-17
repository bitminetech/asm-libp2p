import Requirements.BehaviourPenaltyRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Requirements.MplexHeaderRISCV64Equal
import Models.CtlExtensionsRISCV64
import Requirements.CtlExtensions
noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  request : Address
  actions : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,c.q.offset+c.q.input.length⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,40⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.add (c : Call) : BehaviourPenalty.RISCV64.Call :=
  ⟨c.base+380,c.caller,c.actions+32,c.actions+24⟩

def Call.writable (c : Call) (a : Address) :=
  a = c.actions+16
def Call.owned (c : Call) (a : Address) := Region.Contains ⟨c.actions,40⟩ a
def Call.field (c : Call) (a : Address) := a = c.actions ∨ a = c.actions+8 ∨ a = c.actions+16
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ c.field a) ∨ (n = 1 ∧ ∃ k < c.q.input.length, a = source c.q c.request+word k)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference .riscv64 (storeWord p) c.actions c.q s

def Initialized (s : Machine) :=
  ∀ i : BitVec 5, ∃ w, s.regs.get? (BehaviourPenalty.RISCV64.physicalReg i.toNat).1 = some w

def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (c.base+380) ∧
  t.regs.get? .x10 = some (c.actions+32) ∧ t.regs.get? .x11 = some (c.actions+24) ∧ Initialized t

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  requestPtr : s.regs.get? .x10 = some c.request
  actionPtr : s.regs.get? .x11 = some c.actions
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  requestAligned : c.request.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  bodyImage : BehaviourPenalty.RISCV64.ImageMapped (p.view s) (c.base+380)
  add : repeated c.q → ∀ t, Ready c p s t → BehaviourPenalty.RISCV64.Entry c.add p t
  gprs : Initialized s
  flags : loadWord p s (c.actions+16) = c.q.flags
  unit : loadWord p s (c.actions+24) = 1
  counter : loadWord p s (c.actions+32) = c.q.counter
  inputs : Inputs (p.view s).byteAt (loadWord p s) c.request c.actions c.q

def event (base : Address) (i : Fin 95) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final


def startPath (c : Call) := [event c.base 0 (some (c.actions+16,8)),
      event c.base 1,
      event c.base 2,
      event c.base 3,
      event c.base 4 (some (c.actions,8)),
      event c.base 5,
      event c.base 6 (some (c.actions+8,8)),
      event c.base 7,
      event c.base 8]
def penaltyPath (c : Call) := [event c.base 0 (some (c.actions+16,8)),
      event c.base 1,
      event c.base 2,
      event c.base 93,
      event c.base 94]
def endPath (c : Call) (v : Word) := if v = 0 then [event c.base 86 (some (c.actions+16,8)),
      event c.base 87,
      event c.base 89,
      event c.base 90 (some (c.actions+16,8)),
      event c.base 91,
      event c.base 92] else [event c.base 86 (some (c.actions+16,8)),
      event c.base 87,
      event c.base 88,
      event c.base 89,
      event c.base 90 (some (c.actions+16,8)),
      event c.base 91,
      event c.base 92]

def blockTrace (c : Call) (l : Label) : List Observation :=
  match l.block with
  | .noInput => [event c.base 9,
      event c.base 73,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .enter => [event c.base 9,
      event c.base 10,
      event c.base 11]
  | .short => [event c.base 12,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .advance => [event c.base 12,
      event c.base 13,
      event c.base 14 (some (source c.q c.request+word l.pos,1)),
      event c.base 15,
      event c.base 16,
      event c.base 17,
      event c.base 18,
      event c.base 19,
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 23,
      event c.base 24,
      event c.base 25]
  | .terminal => [event c.base 12,
      event c.base 13,
      event c.base 14 (some (source c.q c.request+word l.pos,1)),
      event c.base 15,
      event c.base 16,
      event c.base 17,
      event c.base 18,
      event c.base 19,
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 23]
  | .tenth => [event c.base 12,
      event c.base 13,
      event c.base 14 (some (source c.q c.request+word l.pos,1)),
      event c.base 15,
      event c.base 16,
      event c.base 17,
      event c.base 26]
  | .overflow => [event c.base 12,
      event c.base 13,
      event c.base 14 (some (source c.q c.request+word l.pos,1)),
      event c.base 15,
      event c.base 16,
      event c.base 17,
      event c.base 26,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .zero => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .wireZero => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 10,
      event c.base 11]
  | .wireBytes => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 10,
      event c.base 11]
  | .wideShort => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 45,
      event c.base 46,
      event c.base 47,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .wide => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 45,
      event c.base 46,
      event c.base 47,
      event c.base 48,
      event c.base 49,
      event c.base 50]
  | .narrowShort => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .narrow => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42,
      event c.base 43,
      event c.base 44,
      event c.base 49,
      event c.base 50]
  | .unknown => [event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 38,
      event c.base 39,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .fixedMore => [event c.base 51,
      event c.base 52 (some (source c.q c.request+word l.pos,1)),
      event c.base 53,
      event c.base 54,
      event c.base 55,
      event c.base 56,
      event c.base 57]
  | .fixedLast => [event c.base 51,
      event c.base 52 (some (source c.q c.request+word l.pos,1)),
      event c.base 53,
      event c.base 54,
      event c.base 55,
      event c.base 56,
      event c.base 57,
      event c.base 58,
      event c.base 67,
      event c.base 68,
      event c.base 69,
      event c.base 70]
  | .integer => [event c.base 27,
      event c.base 59,
      event c.base 60,
      event c.base 61,
      event c.base 67,
      event c.base 68,
      event c.base 69,
      event c.base 70]
  | .oversize => [event c.base 27,
      event c.base 59,
      event c.base 60,
      event c.base 61,
      event c.base 62,
      event c.base 63,
      event c.base 71,
      event c.base 72,
      event c.base 74,
      event c.base 75,
      event c.base 76,
      event c.base 77]
  | .slice => [event c.base 27,
      event c.base 59,
      event c.base 60,
      event c.base 61,
      event c.base 62,
      event c.base 63,
      event c.base 64,
      event c.base 65,
      event c.base 66,
      event c.base 69,
      event c.base 70]

def decisionTrace (c : Call) : Decision → List Observation
  | .absent => [event c.base 78,
      event c.base 79]
  | .skip => [event c.base 78,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 83 (some (c.actions+8,8)),
      event c.base 84,
      event c.base 85,
      event c.base 10,
      event c.base 11]
  | .remember => [event c.base 78,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82,
      event c.base 83 (some (c.actions+8,8)),
      event c.base 84,
      event c.base 85,
      event c.base 10,
      event c.base 11]
def roundTrace (c : Call) (r : Round) :=
  r.labels.flatMap (blockTrace c) ++ decisionTrace c r.decision

def events (c : Call) (xs : List Round) :=
  startPath c ++ xs.flatMap (roundTrace c) ++ endPath c (lastValue c.q)

def ScanRun (c : Call) (_p : Mapping) (s t : Machine) :=
  ∃ xs, Schedule c.q xs ∧ Segment c.base c.caller s (events c xs) t ∧ t.regs.get? .PC = some c.caller

end Libp2p.CtlExtensions.RISCV64
