import Requirements.MsPutRISCV64Equal
import Requirements.MplexHeaderRISCV64Equal
import Models.MsTakeRISCV64
import Requirements.MsTake
noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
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
def Call.stateMem (c : Call) : Region := ⟨c.state,24+c.q.capacity⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,c.q.offset+c.q.incoming.length⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,40⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.state+8 ∨ a = c.state+16 ∨ a = c.actions+24 ∨ a = c.actions+32
def Call.owned (c : Call) (a : Address) := c.stateMem.Contains a ∨ c.actionMem.Contains a
def Call.field (c : Call) (a : Address) :=
  a = c.actions+8 ∨ a = c.actions+16 ∨ a = c.actions ∨ a = c.state+8
def Call.saved (c : Call) (a : Address) := ∃ k < c.q.capacity, a = buffer c.state+word k
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ c.field a) ∨ (n = 1 ∧ (c.saved a ∨ ∃ k < c.q.incoming.length, a = source c.q c.request+word k))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a) ∨ (n = 1 ∧ c.saved a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def storeByte (p : Mapping) (s : Machine) (a : Word) (v : Byte) :=
  VarintLength.RISCV64.patchByte s (p.physical a) v
def data (c : Call) (p : Mapping) (s : Machine) :=
  fill (storeByte p) (storeWord p) s c.state c.q
def result (c : Call) (p : Mapping) (s : Machine) :=
  layout (storeByte p) (storeWord p) s c.state c.actions c.q (reference c.q)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  actionPtr : s.regs.get? .x12 = some c.actions
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  heapValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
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
  writeByte : ∀ a, c.saved a → ∀ t, Stable p s t →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  inputs : Inputs (p.view s).byteAt (loadWord p s) c.state c.request c.actions c.q

def event (base : Address) (i : Fin 56) (data : Option (Address × Nat) := none) : Observation :=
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


def startPath (c : Call) := [event c.base 0 (some (c.actions+8,8)),
      event c.base 1,
      event c.base 2 (some (c.actions+16,8)),
      event c.base 3 (some (c.actions,8)),
      event c.base 4 (some (c.state+8,8)),
      event c.base 5,
      event c.base 6,
      event c.base 7]
def endPath (c : Call) := [event c.base 52 (some (c.actions+24,8)),
      event c.base 53 (some (c.actions+32,8)),
      event c.base 54,
      event c.base 55]
def blockTrace (c : Call) (l : Label) :=
  match l.block with
  | .empty => [event c.base 8,
      event c.base 49,
      event c.base 50]
  | .full => [event c.base 8,
      event c.base 9,
      event c.base 51]
  | .push => [event c.base 8,
      event c.base 9,
      event c.base 10,
      event c.base 11 (some (source c.q c.request+word l.taken,1)),
      event c.base 12,
      event c.base 13 (some (buffer c.state+word (size c.q l.taken),1)),
      event c.base 14,
      event c.base 15,
      event c.base 16 (some (c.state+8,8)),
      event c.base 17,
      event c.base 18,
      event c.base 19]
  | .short => [event c.base 20]
  | .advance => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 25,
      event c.base 26,
      event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30]
  | .terminal => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 25,
      event c.base 26,
      event c.base 27,
      event c.base 28,
      event c.base 29,
      event c.base 30,
      event c.base 31]
  | .tenth => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 32]
  | .incomplete => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36]
  | .badTenth => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 51]
  | .overflow => [event c.base 20,
      event c.base 21,
      event c.base 22 (some (buffer c.state+word l.index,1)),
      event c.base 23,
      event c.base 24,
      event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37,
      event c.base 51]
  | .zero => [event c.base 38,
      event c.base 51]
  | .tooLong => [event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 51]
  | .waitMore => [event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42]
  | .newline => [event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42,
      event c.base 43 (some (c.state+16,8)),
      event c.base 44,
      event c.base 45 (some (buffer c.state+word (size c.q l.taken-1),1)),
      event c.base 46,
      event c.base 47,
      event c.base 48]
  | .wrongEnd => [event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42,
      event c.base 43 (some (c.state+16,8)),
      event c.base 44,
      event c.base 45 (some (buffer c.state+word (size c.q l.taken-1),1)),
      event c.base 46,
      event c.base 51]

def events (c : Call) (xs : List Label) :=
  startPath c ++ xs.flatMap (blockTrace c) ++ endPath c

def Run (c : Call) (_p : Mapping) (s t : Machine) :=
  ∃ xs, Schedule c.q xs ∧ Segment c.base c.caller s (events c xs) t ∧ t.regs.get? .PC = some c.caller

end Libp2p.MsTake.RISCV64
