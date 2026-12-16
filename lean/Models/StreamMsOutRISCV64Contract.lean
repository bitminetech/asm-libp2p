import Requirements.StreamQueueRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Models.GSAllocRISCV64Contract
import Models.IdxDelRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Models.HeapFreeRISCV64Path
import Models.StreamMsOutRISCV64
import Requirements.StreamMsOut
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.StreamMsOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  key : Address
  src : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .x1 | .x2 | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t


open StreamQueue (Bytes Clear)
def Call.frame (c : Call) := c.stack - 192
def Call.codec (c : Call) := c.base - 7872
def Call.buf (c : Call) := c.frame+48
def Call.queue (c : Call) : StreamQueue.RISCV64.Call :=
  ⟨c.base+53488,c.state,c.frame+32,c.frame+56,c.frame,c.base+84,c.q.queue⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.writable (c : Call) (a : Address) :=
  a = c.frame+8 ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨ a = c.frame+48
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.key ∨ a = c.key+8)
def Call.localBytes (c : Call) (x : Word) := (∃ a, c.writable a ∧ Bytes a 8 x) ∨ Bytes c.buf 144 x
def Call.owned (c : Call) (x : Word) := c.localBytes x ∨ c.queue.owned x
abbrev Alias := StreamQueue.RISCV64.Alias
abbrev loadWord := GSAlloc.RISCV64.loadWord
abbrev storeWord := StreamQueue.RISCV64.storeWord
def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+8) c.caller
def pair (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (saved c p s) (c.frame+16) c.state) (c.frame+24) (word c.q.stream)
def spill (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (pair c p s) (c.frame+32) (word c.q.bytes.length)) (c.frame+40) 0
def encoded (c : Call) (p : Mapping) (s : Machine) :=
  MsPut.RISCV64.expected p (spill c p s) c.buf c.q.slice
def packed (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (encoded c p s) (c.frame+32) 0)
    (c.frame+40) (word c.q.frame.length)) c.buf (word c.q.stream)
def result (c : Call) (p : Mapping) (s : Machine) :=
  StreamQueue.RISCV64.result c.queue p (packed c p s)
def EncodeArgs (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .PC = some c.codec ∧ t.regs.get? .x1 = some (c.base+48) ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some (c.frame+32) ∧
  t.regs.get? .x11 = some (c.src) ∧ t.regs.get? .x12 = some c.buf ∧
  t.mem = (spill c p s).mem ∧ loadWord p t (c.frame+32) = word c.q.bytes.length ∧
  loadWord p t (c.frame+40) = 0
def QueueArgs (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .PC = some c.queue.base ∧ t.regs.get? .x1 = some c.queue.caller ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some (c.frame+32) ∧ t.regs.get? .x12 = some (c.frame+56) ∧
  t.mem = (packed c p s).mem ∧ loadWord p t (c.frame+32) = 0 ∧
  loadWord p t (c.frame+40) = word c.q.frame.length ∧ loadWord p t c.buf = word c.q.stream ∧
  ∀ i (hi : i < c.q.frame.length), (p.view t).byteAt (c.frame+56+word i) = c.q.frame[i]

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  valid : Valid c.q
  data : Inputs (loadWord p s) c.key c.q
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.key
  source : s.regs.get? .x12 = some c.src
  sourceSpan : c.src.toNat + c.q.bytes.length ≤ 2^64
  sourceAligned : c.src.toNat % 8 = 0
  stateSpan : c.state.toNat + c.q.heap.extent ≤ 2^64
  keySpan : c.key.toNat + 16 ≤ 2^64
  aligned : c.state.toNat % 8 = 0 ∧ c.key.toNat % 8 = 0
  returnPtr : s.regs.get? .x1 = some c.caller
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  stackAligned : c.stack.toNat % 16 = 0
  room : 224 ≤ c.stack.toNat
  access : ∀ a, c.readable a 8 ∨ c.writable a → a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ 2^64
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  lower : 7872 ≤ c.base.toNat
  upper : c.base.toNat + 53488 + 164 ≤ 2^64
  codecEven : c.codec.toNat % 2 = 0
  queueEven : c.queue.base.toNat % 2 = 0
  encode : ∀ t, EncodeArgs c p s t → MsPut.RISCV64.Boundary p t c.codec
    (c.frame+32) (c.src) c.buf (c.base+48) c.q.slice
  enqueue : ∀ t, QueueArgs c p s t → StreamQueue.RISCV64.Boundary c.queue p t
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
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
  keyApart : Clear (Alias p c.localBytes) c.key 8
  entryApart : Clear (Alias p c.localBytes) (c.key+8) 8
  inputApart : Clear (Alias p c.localBytes) c.src c.q.bytes.length
  stackApart : ∀ a, c.writable a → ∀ b, c.writable b → a ≠ b →
    Clear (Alias p (Bytes b 8)) a 8
  bufferApart : ∀ a, c.writable a → a ≠ c.buf → Clear (Alias p (Bytes c.buf 144)) a 8
  sourceApart : ∀ a, c.writable a → Clear (Alias p (Bytes a 8)) (c.frame+56) 136
  returnApart : Clear (Alias p c.queue.owned) (c.frame+8) 8
  apart : ∀ j < RISCV64.image.length, ¬Alias p c.owned (c.base+word j)
  resumeApart : Clear (Alias p c.owned) c.caller 2

def event (base : Address) (i : Fin 24) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (topic : Machine) : Segment base stop topic [] topic
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final


end Libp2p.StreamMsOut.RISCV64
