import Requirements.MsPutRISCV64Equal
import Requirements.MplexHeaderRISCV64Equal
import Models.CtlIdontwantRISCV64
import Requirements.CtlIdontwant
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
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
  ring : Address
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
def Call.actionMem (c : Call) : Region := ⟨c.actions,64⟩
def Call.ringMem (c : Call) : Region := ⟨c.ring,48*c.q.slots.toNat⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.owned (c : Call) (a : Address) := c.actionMem.Contains a ∨ c.ringMem.Contains a
def Call.writable (c : Call) (a : Address) :=
  a = c.actions+32 ∨ a = c.actions+48 ∨ a = c.actions+56 ∨
    ∃ h, h < c.q.slots ∧ (a = entry c.ring h ∨ a = entry c.ring h+8)
def Call.payload (c : Call) (a : Address) :=
  ∃ h, h < c.q.slots ∧ ∃ j : Nat, j < 32 ∧ a = entry c.ring h+16+word j
def Call.field (c : Call) (a : Address) :=
  ∃ j : Nat, j < 8 ∧ a = c.actions+word (8*j)
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ c.field a) ∨ (n = 1 ∧ ∃ k < c.q.input.length, a = source c.q c.request+word k)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a) ∨ (n = 1 ∧ c.payload a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def storeByte (p : Mapping) (s : Machine) (a : Word) (v : Byte) :=
  VarintLength.RISCV64.patchByte s (p.physical a) v

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (storeByte p) c.actions c.ring c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  requestPtr : s.regs.get? .x10 = some c.request
  ringPtr : s.regs.get? .x12 = some c.ring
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
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ v, (currentlyEnabled .Ext_Zmmul).run t = .ok v t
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
  ringValid : c.ringMem.Valid
  ringAligned : c.ring.toNat % 8 = 0
  distinct : ∀ a, c.actionMem.Contains a → ¬c.ringMem.Contains a
  headBound : c.q.slots ≠ 0 → c.q.head < c.q.slots
  wordSpan : ∀ a, c.writable a → ∀ j < 8, c.owned (address a j)
  byteSpan : ∀ a, c.payload a → c.ringMem.Contains a
  writeByte : ∀ t, Stable p s t → ∀ a, c.payload a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  slotsIn : loadWord p s (c.actions+16) = c.q.slots
  maxMessagesIn : loadWord p s (c.actions+24) = c.q.maxMessages
  budgetIn : loadWord p s (c.actions+32) = c.q.budget
  heartbeatIn : loadWord p s (c.actions+40) = c.q.heartbeat
  headIn : loadWord p s (c.actions+48) = c.q.head
  countIn : loadWord p s (c.actions+56) = c.q.count
  inputs : Inputs (p.view s).byteAt (loadWord p s) c.request c.actions c.q

def event (base : Address) (i : Fin 120) (data : Option (Address × Nat) := none) : Observation :=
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


def blockTrace (c : Call) (l : Label) : List Observation :=
  match l.block with
  | .noInput => [event c.base 14,
      event c.base 78,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .enter => [event c.base 14,
      event c.base 15,
      event c.base 16]
  | .short => [event c.base 17,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .advance => [event c.base 17,
      event c.base 18,
      event c.base 19 (some (source c.q c.request+word l.pos,1)),
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 23,
      event c.base 24,
      event c.base 25,
      event c.base 26,
      event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30]
  | .terminal => [event c.base 17,
      event c.base 18,
      event c.base 19 (some (source c.q c.request+word l.pos,1)),
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 23,
      event c.base 24,
      event c.base 25,
      event c.base 26,
      event c.base 27,
      event c.base 28]
  | .tenth => [event c.base 17,
      event c.base 18,
      event c.base 19 (some (source c.q c.request+word l.pos,1)),
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 31]
  | .overflow => [event c.base 17,
      event c.base 18,
      event c.base 19 (some (source c.q c.request+word l.pos,1)),
      event c.base 20,
      event c.base 21,
      event c.base 22,
      event c.base 31,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .zero => [event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .wireZero => [event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 38,
      event c.base 15,
      event c.base 16]
  | .wireBytes => [event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 15,
      event c.base 16]
  | .wideShort => [event c.base 32,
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
      event c.base 50,
      event c.base 51,
      event c.base 52,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .wide => [event c.base 32,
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
      event c.base 50,
      event c.base 51,
      event c.base 52,
      event c.base 53,
      event c.base 54,
      event c.base 55]
  | .narrowShort => [event c.base 32,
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
      event c.base 45,
      event c.base 46,
      event c.base 47,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .narrow => [event c.base 32,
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
      event c.base 45,
      event c.base 46,
      event c.base 47,
      event c.base 48,
      event c.base 49,
      event c.base 54,
      event c.base 55]
  | .unknown => [event c.base 32,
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
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .fixedMore => [event c.base 56,
      event c.base 57 (some (source c.q c.request+word l.pos,1)),
      event c.base 58,
      event c.base 59,
      event c.base 60,
      event c.base 61,
      event c.base 62]
  | .fixedLast => [event c.base 56,
      event c.base 57 (some (source c.q c.request+word l.pos,1)),
      event c.base 58,
      event c.base 59,
      event c.base 60,
      event c.base 61,
      event c.base 62,
      event c.base 63,
      event c.base 72,
      event c.base 73,
      event c.base 74,
      event c.base 75]
  | .integer => [event c.base 32,
      event c.base 64,
      event c.base 65,
      event c.base 66,
      event c.base 72,
      event c.base 73,
      event c.base 74,
      event c.base 75]
  | .oversize => [event c.base 32,
      event c.base 64,
      event c.base 65,
      event c.base 66,
      event c.base 67,
      event c.base 68,
      event c.base 76,
      event c.base 77,
      event c.base 79,
      event c.base 80,
      event c.base 81,
      event c.base 82]
  | .slice => [event c.base 32,
      event c.base 64,
      event c.base 65,
      event c.base 66,
      event c.base 67,
      event c.base 68,
      event c.base 69,
      event c.base 70,
      event c.base 71,
      event c.base 74,
      event c.base 75]


end Libp2p.CtlIdontwant.RISCV64
