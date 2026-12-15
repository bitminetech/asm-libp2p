import Requirements.MsPutRISCV64Equal
import Models.HeapFreeRISCV64Path
import Models.PBBytesRISCV64
import Requirements.PBBytes
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  actions : Address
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
def Call.dst (c : Call) := dest c.input c.q
def Call.src (c : Call) := source c.actions c.q
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ (∃ i < 32, a = address c.state i) ∨
  (∃ i < c.q.count, a = address c.src i) ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) := a = c.output
def Call.payload (c : Call) (a : Address) := ∃ i < c.q.total, a = address c.dst i
def Call.owned (c : Call) (a : Address) :=
  (∃ w, c.writable w ∧ ∃ j < 8, a = address w j) ∨ c.payload a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (a = c.state ∨ a = c.state+8 ∨ a = c.state+16 ∨ a = c.state+24)) ∨
  (n = 1 ∧ ∃ i < c.q.count, a = address c.src i)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a) ∨ (n = 1 ∧ c.payload a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  resultLayout (MsPut.RISCV64.writeByte p) (storeWord p) c.input c.output c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  actionPtr : s.regs.get? .x11 = some c.actions
  inputPtr : s.regs.get? .x12 = some c.input
  outputPtr : s.regs.get? .x13 = some c.output
  outputAligned : c.output.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  requestSpan : c.state.toNat + 32 ≤ 2^64
  sourceSpan : c.actions.toNat + c.q.src + c.q.count ≤ 2^64
  destSpan : c.input.toNat + c.q.dst + c.q.total ≤ 2^64
  outputSpan : c.output.toNat + 8 ≤ 2^64
  actionAligned : c.actions.toNat % 8 = 0
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ i < 8, ¬c.payload (address c.output i)
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  fields : Fields (loadWord p s) c.state c.q
  bytes : Contents (p.view s).byteAt c.src c.q.bytes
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
  writeByte : ∀ t, Stable p s t → ∀ a, c.payload a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 38) (data : Option (Address × Nat) := none) : Observation :=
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

def keyEnd (c : Call) := address c.dst (wire c.q.key).length
def body (c : Call) := address (keyEnd c) (wire c.q.value).length
def startTrace (c : Call) :=
  [event c.base 0 (some (c.state+16,8)),event c.base 1,event c.base 2 (some (c.state+24,8)),event c.base 3,event c.base 4,event c.base 5 (some (c.state,8)),event c.base 6,event c.base 7,event c.base 8]
def more0 (c : Call) (d : Word) :=
  [event c.base 9,event c.base 10,event c.base 11 (some (d,1)),event c.base 12,event c.base 13,event c.base 14]
def last0 (c : Call) (d : Word) :=
  [event c.base 9,event c.base 15 (some (d,1)),event c.base 16]
def load0 (c : Call) :=
  [event c.base 17 (some (c.state+8,8))]
def more1 (c : Call) (d : Word) :=
  [event c.base 18,event c.base 19,event c.base 20 (some (d,1)),event c.base 21,event c.base 22,event c.base 23]
def last1 (c : Call) (d : Word) :=
  [event c.base 18,event c.base 24 (some (d,1)),event c.base 25]
def load1 (c : Call) :=
  [event c.base 26 (some (c.state+8,8))]
def copyStep (c : Call) (a d : Word) :=
  [event c.base 27,event c.base 28 (some (a,1)),event c.base 29 (some (d,1)),event c.base 30,event c.base 31,event c.base 32,event c.base 33]
def finishTrace (c : Call) :=
  [event c.base 27,event c.base 34,event c.base 35 (some (c.output,8)),event c.base 36,event c.base 37]

def events (c : Call) :=
  startTrace c ++ varTrace (more0 c) (last0 c) c.dst ((wire c.q.key).length-1) ++
    load0 c ++ varTrace (more1 c) (last1 c) (keyEnd c) ((wire c.q.value).length-1) ++
    load1 c ++ payloadTrace (copyStep c) c.src (body c) c.q.count ++ finishTrace c

def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t

end Libp2p.PBBytes.RISCV64
