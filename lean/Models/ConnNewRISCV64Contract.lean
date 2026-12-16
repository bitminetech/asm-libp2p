import Requirements.AllocSlotRISCV64Equal
import Requirements.HeapAllocRISCV64Equal
import Models.ConnNewRISCV64
import Requirements.ConnNew
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.heap.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,16⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,8⟩
def Call.alloc (c : Call) : HeapAlloc.RISCV64.Call :=
  ⟨c.base-224,c.state,c.frame+64,c.frame+72,c.frame,c.base+112,c.q.heap⟩
def Call.row (c : Call) := c.state+slot c.q
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.actions ∨ ∃ i, HeapAlloc.Slot c.q.heap i ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.actionMem.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request) (c.frame+32) c.actions
def setupMem (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (spills c p s) (c.frame+40) (word c.q.table.offset))
    (c.frame+48) (word c.q.table.heads.length)) (c.frame+56) 1680
def reserve (c : Call) (p : Mapping) := AllocSlot.reference (storeWord p) c.state c.actions c.q.table
def checked (c : Call) (p : Mapping) (s : Machine) := reserve c p (setupMem c p s)
def buffer (c : Call) (p : Mapping) (m : Machine) :=
  HeapAlloc.expected (storeWord p) c.state (c.frame+72) c.q.heap (storeWord p m (c.frame+64) 65552)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (reserve c p) (buffer c p) c.state c.actions c.q (setupMem c p s)
def Args (c : Call) (t : Machine) (pc lr x y z : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some x ∧ t.regs.get? .x11 = some y ∧ t.regs.get? .x12 = some z

def Entry (c : Call) (p : Mapping) (x : Machine) :=
  AllocSlot.RISCV64.Boundary p x (c.base-73200) (c.frame+40) c.state c.actions (c.base+56) c.q.table
def Lookup (c : Call) (x y : Machine) :=
  AllocSlot.RISCV64.Run x y (c.base-73200) (c.frame+40) c.state c.actions (c.base+56) c.q.table

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  actionPtr : s.regs.get? .x12 = some c.actions
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 80 ≤ c.stack.toNat
  heapValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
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
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  lookupEven : (c.base-73200).toNat % 2 = 0
  heapEven : (c.base-224).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  lookupEntry : ∀ t : Machine, Stable p s t →
    Args c t (c.base-73200) (c.base+56) (c.frame+40) c.state c.actions →
    t.mem = (setupMem c p s).mem → Entry c p t
  heapEntry : needsHeap c.q → ∀ t : Machine, Stable p s t →
    Args c t (c.base-224) (c.base+112) c.state (c.frame+64) (c.frame+72) →
    t.mem = (storeWord p (checked c p s) (c.frame+64) 65552).mem →
    HeapAlloc.RISCV64.Boundary c.alloc p t

def event (base : Address) (i : Fin 62) (data : Option (Address × Nat) := none) : Observation :=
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

def initial (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5,
   event c.base 6 (some (c.state+1296,8)),
   event c.base 7 (some (c.frame+40,8)),
   event c.base 8 (some (c.state+1304,8)),
   event c.base 9 (some (c.frame+48,8)),
   event c.base 10,
   event c.base 11 (some (c.frame+56,8)),
   event c.base 12,
   event c.base 13]

def test (c : Call) : List Observation :=
  [event c.base 14 (some (c.frame+32,8)),
   event c.base 15 (some (c.actions,8)),
   event c.base 16]

def flags (c : Call) : List Observation :=
  [event c.base 17 (some (c.frame+16,8)),
   event c.base 18 (some (c.frame+24,8)),
   event c.base 19 (some (c.request,8)),
   event c.base 20,
   event c.base 21]

def heapPath (c : Call) : List Observation :=
  [event c.base 22,
   event c.base 23,
   event c.base 24 (some (c.frame+64,8)),
   event c.base 25,
   event c.base 26,
   event c.base 27]

def receive (c : Call) : List Observation :=
  [event c.base 28 (some (c.frame+16,8)),
   event c.base 29 (some (c.frame+24,8)),
   event c.base 30 (some (c.frame+32,8)),
   event c.base 31 (some (c.actions,8)),
   event c.base 32 (some (c.frame+72,8)),
   event c.base 33]

def release (c : Call) : List Observation :=
  [event c.base 34,
   event c.base 35 (some (c.row,8)),
   event c.base 36,
   event c.base 37,
   event c.base 38 (some (c.row,8)),
   event c.base 39 (some (c.actions,8)),
   event c.base 40]

def install (c : Call) : List Observation :=
  [event c.base 41,
   event c.base 42 (some (c.row+128,8))]

def publishPath (c : Call) : List Observation :=
  [event c.base 43,
   event c.base 44 (some (c.request,8)),
   event c.base 45 (some (c.row+8,8)),
   event c.base 46,
   event c.base 47 (some (c.row+16,8)),
   event c.base 48 (some (c.row+1520,8)),
   event c.base 49 (some (c.row+1464,8)),
   event c.base 50 (some (c.row+1544,8)),
   event c.base 51 (some (c.request+8,8)),
   event c.base 52 (some (c.state+704,8)),
   event c.base 53,
   event c.base 54 (some (c.row+64,8)),
   event c.base 55 (some (c.state+1584,8)),
   event c.base 56,
   event c.base 57 (some (c.state+1584,8))]

def epilogue (c : Call) : List Observation :=
  [event c.base 58,
   event c.base 59 (some (c.frame,8)),
   event c.base 60,
   event c.base 61]

def selectPath (c : Call) := if slot c.q = 0 then test c else test c ++ flags c
def receivePath (c : Call) := receive c ++ if rx c.q = 0 then release c else install c

def SegmentAt (c : Call) := Segment c.base c.caller

open scoped Classical in
def HeapRun (c : Call) (p : Mapping) (s t : Machine) :=
  if needsHeap c.q then ∃ x y, SegmentAt c s (heapPath c) x ∧
    HeapAlloc.RISCV64.Boundary c.alloc p x ∧ HeapAlloc.RISCV64.Run c.alloc x y ∧ SegmentAt c y (receivePath c) t
  else s = t

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y z v w, SegmentAt c s (initial c) x ∧ Entry c p x ∧ Lookup c x y ∧
    SegmentAt c y (selectPath c) z ∧ HeapRun c p z v ∧
    (if offset c.q = 0 then v = w else SegmentAt c v (publishPath c) w) ∧ SegmentAt c w (epilogue c) t

end Libp2p.ConnNew.RISCV64
