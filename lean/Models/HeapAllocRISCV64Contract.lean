import Requirements.MsPutRISCV64Equal
import Models.HeapFreeRISCV64Path
import Models.HeapAllocRISCV64
import Requirements.HeapAlloc
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  input : Address
  output : Address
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
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ (∃ i < 8, a = address c.input i) ∨ ∃ i < 2, a = address c.caller i
def Call.field (c : Call) (a : Address) := ∃ i, Slot c.q i ∧ a = c.state+word i
def Call.writable (c : Call) (a : Address) := a = c.output ∨ c.field a
def Call.owned (c : Call) (a : Address) :=
  ∃ w, c.writable w ∧ ∃ j < 8, a = address w j
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.input ∨ c.field a)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  expected (storeWord p) c.state c.output c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  outputPtr : s.regs.get? .x12 = some c.output
  outputAligned : c.output.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  stateSpan : c.state.toNat + c.q.extent ≤ 2^64
  inputSpan : c.input.toNat + 8 ≤ 2^64
  outputSpan : c.output.toNat + 8 ≤ 2^64
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ i, Slot c.q i → ∀ j < 8, ∀ l < 8,
    address c.output j ≠ address (c.state+word i) l
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  fields : Inputs (loadWord p s) c.state c.input c.q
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

def event (base : Address) (i : Fin 55) (data : Option (Address × Nat) := none) : Observation :=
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

def record (c : Call) : Action → List Observation
  | .start =>
      [event c.base 0 (some (c.input,8)),
      event c.base 1,
      event c.base 2,
      event c.base 3,
      event c.base 4 (some (c.state+1472,8))]
  | .grow _ =>
      [event c.base 5,
      event c.base 6,
      event c.base 7,
      event c.base 8,
      event c.base 9,
      event c.base 10,
      event c.base 11]
  | .ready _ =>
      [event c.base 5,
      event c.base 6,
      event c.base 7,
      event c.base 12,
      event c.base 13]
  | .tooLarge =>
      [event c.base 5,
      event c.base 52 (some (c.output,8)),
      event c.base 53,
      event c.base 54]
  | .advance k =>
      [event c.base 14 (some (c.state+word (head k),8)),
      event c.base 15,
      event c.base 16,
      event c.base 17,
      event c.base 18,
      event c.base 19,
      event c.base 20]
  | .exhausted k =>
      [event c.base 14 (some (c.state+word (head k),8)),
      event c.base 15,
      event c.base 16,
      event c.base 52 (some (c.output,8)),
      event c.base 53,
      event c.base 54]
  | .take k pos =>
      [event c.base 14 (some (c.state+word (head k),8)),
      event c.base 15,
      event c.base 21 (some (c.state+1464,8)),
      event c.base 22,
      event c.base 23,
      event c.base 24 (some (c.output,8)),
      event c.base 25,
      event c.base 26 (some (c.state+word (c.q.start+pos+8),8)),
      event c.base 27 (some (c.state+word (head k),8)),
      event c.base 28] ++
      (c.q.next pos).elim [] (fun y => [event c.base 29,
      event c.base 30,
      event c.base 31 (some (c.state+word (c.q.start+y+16),8))])
  | .split k pos =>
      [event c.base 32,
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36,
      event c.base 37 (some (c.state+word (head k),8)),
      event c.base 38,
      event c.base 39,
      event c.base 40,
      event c.base 41,
      event c.base 42 (some (c.state+word (c.q.start+pos+2^k),8)),
      event c.base 43 (some (c.state+word (c.q.start+pos+2^k+8),8)),
      event c.base 44 (some (c.state+word (c.q.start+pos+2^k+16),8)),
      event c.base 45]
  | .finish _ pos =>
      [event c.base 32,
      event c.base 46 (some (c.state+word (c.q.start+pos),8)),
      event c.base 47 (some (c.state+1976,8)),
      event c.base 48,
      event c.base 49 (some (c.state+1976,8)),
      event c.base 50,
      event c.base 51]
def events (c : Call) := (plan c.q).flatMap (record c)
def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t

end Libp2p.HeapAlloc.RISCV64
