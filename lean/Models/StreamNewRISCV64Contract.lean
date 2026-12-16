import Requirements.AllocSlotRISCV64Equal
import Models.StreamNewRISCV64
import Requirements.StreamNew
noncomputable section
namespace Libp2p.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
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
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,24⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,8⟩
def Call.row (c : Call) := c.state+slot c.q
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.actions ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.actionMem.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request) (c.frame+32) c.actions
def setupMem (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (spills c p s) (c.frame+40) (word c.q.table.offset))
    (c.frame+48) (word c.q.table.heads.length)) (c.frame+56) 368
def reserve (c : Call) (p : Mapping) := AllocSlot.reference (storeWord p) c.state c.actions c.q.table
def checked (c : Call) (p : Mapping) (s : Machine) := reserve c p (setupMem c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) c.state c.actions c.q (setupMem c p s)
def Args (c : Call) (t : Machine) (pc lr x y z : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some x ∧ t.regs.get? .x11 = some y ∧ t.regs.get? .x12 = some z

def Entry (c : Call) (p : Mapping) (x : Machine) :=
  AllocSlot.RISCV64.Boundary p x (c.base-26592) (c.frame+40) c.state c.actions (c.base+80) c.q.table
def Lookup (c : Call) (x y : Machine) :=
  AllocSlot.RISCV64.Run x y (c.base-26592) (c.frame+40) c.state c.actions (c.base+80) c.q.table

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
  stateValid : c.stateMem.Valid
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
  lookupEven : (c.base-26592).toNat % 2 = 0
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  inputs : Inputs (loadWord p s) c.state c.request c.q
  lookupEntry : ∀ t : Machine, Stable p s t →
    Args c t (c.base-26592) (c.base+80) (c.frame+40) c.state c.actions →
    t.mem = (setupMem c p s).mem → Entry c p t

def event (base : Address) (i : Fin 77) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 5 (some (c.request,8)),
   event c.base 6,
   event c.base 7 (some (c.state+conn c.q+1528,8)),
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11 (some (c.state+1312,8)),
   event c.base 12 (some (c.frame+40,8)),
   event c.base 13 (some (c.state+1320,8)),
   event c.base 14,
   event c.base 15 (some (c.frame+48,8)),
   event c.base 16,
   event c.base 17 (some (c.frame+56,8)),
   event c.base 18,
   event c.base 19]

def test (c : Call) : List Observation :=
  [event c.base 20 (some (c.frame+32,8)),
   event c.base 21 (some (c.actions,8)),
   event c.base 22]

def publishPath (c : Call) : List Observation :=
  [event c.base 23 (some (c.frame+16,8)),
   event c.base 24 (some (c.frame+24,8)),
   event c.base 25,
   event c.base 26 (some (c.request,8)),
   event c.base 27,
   event c.base 28 (some (c.state+1296,8)),
   event c.base 29,
   event c.base 30,
   event c.base 31,
   event c.base 32,
   event c.base 33,
   event c.base 34,
   event c.base 35,
   event c.base 36,
   event c.base 37 (some (c.row+8,8)),
   event c.base 38 (some (c.request+8,8)),
   event c.base 39 (some (c.row+16,8)),
   event c.base 40 (some (c.request+16,8)),
   event c.base 41 (some (c.row+24,8)),
   event c.base 42 (some (c.state+conn c.q+16,8)),
   event c.base 43 (some (c.row+56,8)),
   event c.base 44,
   event c.base 45 (some (c.row+64,8)),
   event c.base 46 (some (c.row+72,8)),
   event c.base 47,
   event c.base 48 (some (c.row+88,8)),
   event c.base 49 (some (c.row+96,8)),
   event c.base 50 (some (c.row+120,8)),
   event c.base 51 (some (c.state+conn c.q+1520,8)),
   event c.base 52 (some (c.row+112,8)),
   event c.base 53 (some (c.frame+40,8)),
   event c.base 54,
   event c.base 55,
   event c.base 56,
   event c.base 57,
   event c.base 58,
   event c.base 59,
   event c.base 60,
   event c.base 61,
   event c.base 62 (some (c.state+conn c.q+1520,8)),
   event c.base 63 (some (c.state+conn c.q+1528,8)),
   event c.base 64,
   event c.base 65 (some (c.state+conn c.q+1528,8)),
   event c.base 66,
   event c.base 67]

def backPath (c : Call) : List Observation :=
  [event c.base 68,
   event c.base 69,
   event c.base 70,
   event c.base 71,
   event c.base 72 (some (c.state+previous c.q+120,8))]

def epilogue (c : Call) : List Observation :=
  [event c.base 73,
   event c.base 74 (some (c.frame,8)),
   event c.base 75,
   event c.base 76]

def SegmentAt (c : Call) := Segment c.base c.caller

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y z v w, SegmentAt c s (initial c) x ∧ Entry c p x ∧ Lookup c x y ∧
    SegmentAt c y (test c) z ∧
    (if slot c.q = 0 then z = v else SegmentAt c z (publishPath c) v) ∧
    (if slot c.q = 0 ∨ c.q.head = -1 then v = w else SegmentAt c v (backPath c) w) ∧
    SegmentAt c w (epilogue c) t

end Libp2p.StreamNew.RISCV64
