import Models.GSAllocRISCV64Contract
import Models.IdxDelRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Models.HeapFreeRISCV64Path
import Models.StreamQueueRISCV64
import Requirements.StreamQueue
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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


def Call.frame (c : Call) := c.stack - 32
def Call.alloc (c : Call) : GSAlloc.RISCV64.Call :=
  ⟨c.base-240,c.state,c.key,c.frame,c.base+32,c.q.heap⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.stackWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16 ∨ a = c.frame+24
def Call.writable (c : Call) (a : Address) :=
  c.stackWord a ∨ (c.q.offset ≠ 0 ∧
    (a = link c.state c.q ∨ a = slot c.state c.q+96 ∨ a = slot c.state c.q+104))
def Call.payload (c : Call) (a : Address) := c.q.offset ≠ 0 ∧ Bytes (dst c.state c.q) c.q.count a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (c.stackWord a ∨ a = c.key ∨ a = c.key+8 ∨ a = c.key+16 ∨
    a = slot c.state c.q+96 ∨ a = slot c.state c.q+104)) ∨ (n = 1 ∧ Bytes c.src c.q.count a)
def Call.localBytes (c : Call) (x : Word) := ∃ a, c.stackWord a ∧ Bytes a 8 x
def Call.prior (c : Call) (x : Word) := c.localBytes x ∨ Allocated c.state c.key c.q x
def Call.owned (c : Call) (x : Word) := c.localBytes x ∨ Writes c.state c.key c.q x
def Alias (p : Mapping) (P : Word → Prop) (x : Word) := ∃ a, P a ∧ p.physical x = p.physical a
abbrev loadWord := GSAlloc.RISCV64.loadWord
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+24) c.caller
def pair (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s c.frame c.state) (c.frame+8) c.key
def spill (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (pair c p s) (c.frame+16) c.src
def result (c : Call) (p : Mapping) (s : Machine) :=
  if c.q.count = 0 then saved c p s else
    reference (storeWord p) (MsPut.RISCV64.writeByte p) c.state c.key c.q (spill c p (saved c p s))
def allocState (c : Call) (s : Machine) :=
  put (put (put s .x1 c.alloc.caller) .x2 c.frame) .PC c.alloc.base

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  valid : Valid c.q
  data : Metadata (loadWord p s) c.state c.key c.q
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.key
  source : s.regs.get? .x12 = some c.src
  stateSpan : c.state.toNat + c.q.heap.extent ≤ 2^64
  keySpan : c.key.toNat + 24 ≤ 2^64
  srcSpan : c.src.toNat + c.q.count ≤ 2^64
  aligned : c.state.toNat % 8 = 0 ∧ c.key.toNat % 8 = 0 ∧ c.src.toNat % 8 = 0
  bytes : ∀ i (hi : i < c.q.count), (p.view s).byteAt (c.src+word i) = c.q.bytes[i]
  returnPtr : s.regs.get? .x1 = some c.caller
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  stackAligned : c.stack.toNat % 16 = 0
  room : 32 ≤ c.stack.toNat
  access : ∀ a, c.readable a 8 ∨ c.writable a → a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ 2^64
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  lower : 240 ≤ c.base.toNat
  alloc : c.q.count ≠ 0 → GSAlloc.RISCV64.Boundary c.alloc p (allocState c s)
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
  writeByte : ∀ t, Stable p s t → ∀ a, c.payload a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  heapMap : ∀ i v, (some i,v) ∈ GSAlloc.reference c.q.heap → ∀ j < 8,
    p.physical (c.state+word i+word j) = p.physical (c.state+word i)+word j
  offsetMap : ∀ j < 8, p.physical (c.key+word j) = p.physical c.key+word j
  allocCode : Clear (Alias p c.localBytes) c.alloc.base GSAlloc.RISCV64.image.length
  heapData : ∀ i, GSAlloc.Slot c.q.heap i → Clear (Alias p c.localBytes) (c.state+word i) 8
  stackApart : ∀ a, c.stackWord a → ∀ b, c.stackWord b → a ≠ b →
    Clear (Alias p (Bytes b 8)) a 8
  reserved : ∀ a, c.stackWord a → Clear (Alias p (Writes c.state c.key c.q)) a 8
  offsetApart : Clear (Alias p (HeapByte c.state c.q)) c.key 8
  countApart : Clear (Alias p c.prior) (c.key+8) 8
  rowApart : Clear (Alias p c.prior) (c.key+16) 8
  tailApart : Clear (Alias p c.prior) (slot c.state c.q+96) 8
  totalApart : Clear (Alias p c.prior) (slot c.state c.q+104) 8
  borrowed : Clear (Alias p c.owned) c.src c.q.count
  apart : ∀ j < RISCV64.image.length, ¬Alias p c.owned (c.base+word j)
  resumeApart : Clear (Alias p c.owned) c.caller 2

def event (base : Address) (i : Fin 41) (data : Option (Address × Nat) := none) : Observation :=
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


end Libp2p.StreamQueue.RISCV64
