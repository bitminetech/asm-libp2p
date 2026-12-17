import Requirements.McDropTailRISCV64Equal
import Requirements.IdxAddRISCV64Equal
import Models.McPutRISCV64
import Requirements.McPut
noncomputable section
namespace Libp2p.McPut.RISCV64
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
def Call.frame (c : Call) := c.stack-32
def Call.localMem (c : Call) : Region := ⟨c.frame,32⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,144⟩
def Call.nested (c : Call) : Region := ⟨c.frame-32,32⟩
def Call.row (c : Call) := McPut.row c.state c.q
def Call.index (c : Call) := indexBase c.state c.q
def Call.drop (c : Call) : McDropTail.RISCV64.Call :=
  ⟨c.base-112,c.state,c.request+32,c.frame,c.base+36,dropRequest c.q⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.state+1544 ∨ a = c.state+1552 ∨
    ∃ i, i % 8 = 0 ∧ i+8 ≤ stride c.q ∧ a = c.row+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.localWord a ∨ a = c.state+1392 ∨ a = c.state+1400 ∨ a = c.state+1552 ∨
    ∃ i, i % 8 = 0 ∧ i+8 ≤ 144 ∧ a = c.request+word i)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+8) c.state) (c.frame+16) c.request
def dropped (c : Call) (p : Mapping) (s : Machine) :=
  evict (IdxDel.RISCV64.storeCell p) (storeWord p) (McDropTail.RISCV64.saved c.drop p) (McDropTail.RISCV64.spill c.drop p) id c.state c.q (spills c p s)
def indexed (c : Call) (p : Mapping) (s : Machine) :=
  addIndex (IdxDel.RISCV64.storeCell p) c.state c.q (dropped c p s)
def filled (c : Call) (p : Mapping) (s : Machine) :=
  fill (storeWord p) c.state c.q (indexed c p s)
def cleared (c : Call) (p : Mapping) (s : Machine) :=
  clear (storeWord p) c.state c.q (filled c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (IdxDel.RISCV64.storeCell p) (storeWord p) (McDropTail.RISCV64.saved c.drop p) (McDropTail.RISCV64.spill c.drop p) id id c.state c.q (spills c p s)
def Args (c : Call) (t : Machine) (pc lr state key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some state ∧ t.regs.get? .x11 = some key
def Insertion (c : Call) (p : Mapping) (t : Machine) :=
  IdxAdd.RISCV64.EntryBoundary p t (c.base-1584) c.index (c.request+8) (c.base+60) (insert c.q) c.q.cells
def InsertionRun (c : Call) (t u : Machine) :=
  IdxAdd.RISCV64.Run t u (c.base-1584) c.index (c.request+8) (c.base+60) (insert c.q) c.q.cells

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 64 ≤ c.stack.toNat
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
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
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
  nestedValid : c.nested.Valid
  separate : ∀ a, c.nested.Contains a → ¬c.stateMem.Contains a
  nestedMap : ∀ i, i+8 ≤ 32 → ∀ j < 8,
    p.physical (address (c.frame-32+word i) j) = address (p.physical (c.frame-32+word i)) j
  heapMap : ∀ i, i+8 ≤ c.q.extent → i % 8 = 0 → ∀ j < 8,
    p.physical (address (c.state+word i) j) = address (p.physical (c.state+word i)) j
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  allocEven : (c.base-112).toNat % 2 = 0
  freeEven : (c.base-1584).toNat % 2 = 0
  cells : ∀ i < 2*c.q.capacity, ∀ j < 4,
    p.physical (address (IdxDel.cell c.index i) j) = address (p.physical (IdxDel.cell c.index i)) j
  inputs : Inputs (loadWord p s) c.state c.request c.q
  dropEntry : full c.q → ∀ t : Machine, Stable p s t →
    Args c t (c.base-112) (c.base+36) c.state (c.request+32) →
    t.mem = (spills c p s).mem → McDropTail.RISCV64.Boundary c.drop p t
  insertEntry : ∀ t : Machine, Stable p s t →
    Args c t (c.base-1584) (c.base+60) c.index (c.request+8) →
    t.mem = (dropped c p s).mem → Insertion c p t

def event (base : Address) (i : Fin 58) (data : Option (Address × Nat) := none) : Observation :=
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

def startPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4 (some (c.state+1552,8)),
   event c.base 5 (some (c.state+1400,8)),
   event c.base 6]
def dropPath (c : Call) : List Observation :=
  [event c.base 7,
   event c.base 8]
def indexPath (c : Call) : List Observation :=
  [event c.base 9 (some (c.frame+8,8)),
   event c.base 10 (some (c.frame+16,8)),
   event c.base 11 (some (c.request,8)),
   event c.base 12,
   event c.base 13,
   event c.base 14]
def reloadPath (c : Call) : List Observation :=
  [event c.base 15 (some (c.frame+8,8)),
   event c.base 16 (some (c.frame+16,8)),
   event c.base 17 (some (c.request+24,8)),
   event c.base 18 (some (c.request+64,8)),
   event c.base 19]
def fillPath (c : Call) : List Observation :=
  [event c.base 20 (some (c.request+72,8)),
   event c.base 21 (some (c.row,8)),
   event c.base 22 (some (c.request+80,8)),
   event c.base 23 (some (c.row+8,8)),
   event c.base 24 (some (c.request+88,8)),
   event c.base 25 (some (c.row+16,8)),
   event c.base 26 (some (c.request+96,8)),
   event c.base 27 (some (c.row+24,8)),
   event c.base 28 (some (c.request+104,8)),
   event c.base 29 (some (c.row+32,8)),
   event c.base 30 (some (c.request+112,8)),
   event c.base 31 (some (c.row+40,8)),
   event c.base 32 (some (c.request+120,8)),
   event c.base 33 (some (c.row+48,8)),
   event c.base 34 (some (c.request+128,8)),
   event c.base 35 (some (c.row+56,8)),
   event c.base 36 (some (c.request+136,8)),
   event c.base 37 (some (c.row+64,8)),
   event c.base 38,
   event c.base 39 (some (c.row+72,8)),
   event c.base 40 (some (c.request+56,8)),
   event c.base 41,
   event c.base 42]
def loopPath (c : Call) (n : Nat) : List Observation :=
  [event c.base 43 (some (cursor c.state c.q n,8)),
   event c.base 44,
   event c.base 45]
def testPath (c : Call) : List Observation :=
  [event c.base 46 (some (c.state+1400,8)),
   event c.base 47,
   event c.base 48]
def wrapPath (c : Call) : List Observation :=
  [event c.base 49]
def exitPath (c : Call) : List Observation :=
  [event c.base 50 (some (c.state+1544,8)),
   event c.base 51 (some (c.state+1552,8)),
   event c.base 52,
   event c.base 53 (some (c.state+1552,8)),
   event c.base 54,
   event c.base 55 (some (c.frame,8)),
   event c.base 56,
   event c.base 57]

def resetPath (c : Call) (n : Nat) := (List.range n).flatMap (loopPath c)

def SegmentAt (c : Call) := Segment c.base c.caller
def Eviction (c : Call) (p : Mapping) (s t : Machine) :=
  if full c.q then ∃ x, SegmentAt c s (dropPath c) x ∧ McDropTail.RISCV64.Boundary c.drop p x ∧
    McDropTail.RISCV64.Run c.drop x t
  else s = t
def postPath (c : Call) := reloadPath c ++ fillPath c ++ resetPath c c.q.tx ++ testPath c ++ (if wraps c.q then wrapPath c else []) ++ exitPath c
def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y z v, SegmentAt c s (startPath c) x ∧ Eviction c p x y ∧ SegmentAt c y (indexPath c) z ∧
    Insertion c p z ∧ InsertionRun c z v ∧ SegmentAt c v (postPath c) t

end Libp2p.McPut.RISCV64
