import Requirements.StreamNewRISCV64Equal
import Requirements.StreamMsOutRISCV64Equal
import Requirements.StreamProposeRISCV64Equal
import Requirements.StreamFreeRISCV64Equal
import Requirements.HeapFreeRISCV64Equal
import Models.StreamOpenRISCV64
import Requirements.StreamOpen
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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
def Call.frame (c : Call) := c.stack-208
def Call.localMem (c : Call) : Region := ⟨c.frame,208⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,40⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,8⟩
def Call.row (c : Call) := c.state+slot c.q
def Call.nested (c : Call) : Region := ⟨c.frame-1024,1024⟩
def Call.constant (c : Call) : Region := ⟨c.base-63704,19⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ c.constant.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  ∃ i, i % 8 = 0 ∧ i+8 ≤ 208 ∧ a = c.frame+word i
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.actions ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.actionMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 48 ≤ i ∧ i < 208 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16 ∨ a = c.request+24 ∨ a = c.request+32)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def Call.alloc (c : Call) : StreamNew.RISCV64.Call :=
  ⟨c.base-52336,c.state,c.frame+48,c.frame+72,c.frame,c.base+100,(create c.q)⟩
def Call.greet (c : Call) : StreamMsOut.RISCV64.Call :=
  ⟨c.base-55712,c.state,c.frame+48,c.base-63704,c.frame,c.base+188,(hello c.q)⟩
def Call.offer (c : Call) : StreamPropose.RISCV64.Call :=
  ⟨c.base-55984,c.state,c.frame+48,c.frame,c.base+204,c.q.offer⟩
def Call.dispose (c : Call) : StreamFree.RISCV64.Call :=
  ⟨c.base-880,c.state,c.frame+48,c.frame,c.base+400,c.q.cleanup⟩
def Call.drop (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-80192,c.state,c.request+24,c.frame,c.base+420,c.q.unused⟩

def spills (c : Call) (p : Mapping) (s : Machine) :=
  let m := storeWord p s (c.frame+8) c.caller
  let m := storeWord p m (c.frame+16) c.state
  let m := storeWord p m (c.frame+24) c.request
  storeWord p m (c.frame+32) c.actions

def initial (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+48) (conn c.q)

def allocation (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (storeWord p m (c.frame+56) (wire c.q)) (c.frame+64) 1

def allocMem (c : Call) (p : Mapping) (s : Machine) :=
  allocation c p (reserve (storeWord p) c.state c.q (initial c p s))

def allocated (c : Call) (p : Mapping) (s : Machine) :=
  StreamNew.RISCV64.result c.alloc p (allocMem c p s)

def selected (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (allocated c p s) (c.frame+48) (slot c.q)

def greeting (c : Call) (p : Mapping) (m : Machine) := storeWord p m (c.frame+56) 19

def greetMem (c : Call) (p : Mapping) (s : Machine) :=
  greeting c p (configure (storeWord p) c.state c.q (selected c p s))

def offerMem (c : Call) (p : Mapping) (s : Machine) :=
  StreamMsOut.RISCV64.result c.greet p (greetMem c p s)

def offered (c : Call) (p : Mapping) (s : Machine) :=
  StreamPropose.RISCV64.result c.offer p (offerMem c p s)

def abandoned (c : Call) (p : Mapping) (s : Machine) :=
  if StreamMsOut.status (hello c.q) ≠ 0 then offerMem c p s else offered c p s

def dropMem (c : Call) (p : Mapping) (s : Machine) := allocated c p s

def pack (c : Call) (p : Mapping) (m : Machine) :=
  let base := c.state
  let row := base + slot c.q
  let owner := base + conn c.q
  let next := loadWord p m (row+112)
  let successor := if next = -1 then 0 else loadWord p m (base+1312) + next * 368 + 120
  let u := storeWord p m (c.frame+80) (conn c.q)
  let u := storeWord p u (c.frame+56) (0)
  let u := storeWord p u (c.frame+104) (0)
  let u := storeWord p u (c.frame+64) (loadWord p m (row+288))
  let u := storeWord p u (c.frame+88) (conn c.q+1520)
  let u := storeWord p u (c.frame+72) (loadWord p m (owner+1520))
  let u := storeWord p u (c.frame+160) (loadWord p m (owner+1528))
  let u := storeWord p u (c.frame+168) (loadWord p m (owner+1544))
  let u := storeWord p u (c.frame+176) (loadWord p m (owner+1464))
  let u := storeWord p u (c.frame+112) (loadWord p m (row+24))
  let u := storeWord p u (c.frame+120) (loadWord p m (row+96))
  let u := storeWord p u (c.frame+128) (loadWord p m (row+104))
  let u := storeWord p u (c.frame+136) ((loadWord p m row <<< 32) >>> 32)
  let u := storeWord p u (c.frame+144) (next)
  let u := storeWord p u (c.frame+152) (-1)
  let u := storeWord p u (c.frame+96) (successor)
  u

def disposeMem (c : Call) (p : Mapping) (s : Machine) := pack c p (abandoned c p s)

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p)
    (fun m =>
      let u := StreamNew.RISCV64.result c.alloc p (allocation c p m)
      if slot c.q = 0 then u else storeWord p u (c.frame+48) (slot c.q))
    (fun m => StreamMsOut.RISCV64.result c.greet p (greeting c p m))
    (StreamPropose.RISCV64.result c.offer p)
    (fun m => StreamFree.RISCV64.result c.dispose p (pack c p m))
    (HeapFree.RISCV64.result c.drop p) c.state c.actions c.q (initial c p s)

def Args (c : Call) (t : Machine) (pc lr key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some key

def allocArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t (c.base-52336) (c.base+100) (c.frame+48) ∧
  t.regs.get? .x12 = some (c.frame+72) ∧ t.mem = (allocMem c p s).mem

def greetArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t (c.base-55712) (c.base+188) (c.frame+48) ∧
  t.regs.get? .x12 = some (c.base-63704) ∧ t.mem = (greetMem c p s).mem

def offerArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t (c.base-55984) (c.base+204) (c.frame+48) ∧
  t.mem = (offerMem c p s).mem

def disposeArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t (c.base-880) (c.base+400) (c.frame+48) ∧
  t.mem = (disposeMem c p s).mem

def dropArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t (c.base-80192) (c.base+420) (c.request+24) ∧
  t.mem = (dropMem c p s).mem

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
  space : 1232 ≤ c.stack.toNat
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
  allocEven : (c.base-52336).toNat % 2 = 0
  greetEven : (c.base-55712).toNat % 2 = 0
  offerEven : (c.base-55984).toNat % 2 = 0
  disposeEven : (c.base-880).toNat % 2 = 0
  dropEven : (c.base-80192).toNat % 2 = 0
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  inputs : Inputs (loadWord p s) c.state c.request c.q
  nestedValid : c.nested.Valid
  literalValid : c.constant.Valid
  allocEntry : ∀ t, Stable p s t → allocArgs c p s t → StreamNew.RISCV64.Boundary c.alloc p t
  allocSpace : ∀ a, c.alloc.owned a → c.rest a
  greetEntry : slot c.q ≠ 0 → ∀ t, Stable p s t → greetArgs c p s t → StreamMsOut.RISCV64.Boundary c.greet p t
  greetSpace : slot c.q ≠ 0 → ∀ a, c.greet.owned a → c.edits a
  offerEntry : ready c.q → ∀ t, Stable p s t → offerArgs c p s t → StreamPropose.RISCV64.Boundary c.offer p t
  offerSpace : ready c.q → ∀ a, c.offer.owned a → c.edits a
  disposeEntry : release c.q → ∀ t, Stable p s t → disposeArgs c p s t → StreamFree.RISCV64.Boundary c.dispose p t
  disposeSpace : release c.q → ∀ a, c.dispose.owned a → c.edits a
  dropEntry : slot c.q = 0 → ∀ t, Stable p s t → dropArgs c p s t → HeapFree.RISCV64.Boundary c.drop p t
  dropSpace : slot c.q = 0 → ∀ a, c.drop.owned a → c.edits a

def event (base : Address) (i : Fin 112) (data : Option (Address × Nat) := none) : Observation :=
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

def savePath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame+8,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5 (some (c.request,8)),
   event c.base 6 (some (c.frame+48,8)),
   event c.base 7,
   event c.base 8 (some (c.state+conn c.q+8,8)),
   event c.base 9,
   event c.base 10,
   event c.base 11]
def muxPath (c : Call) : List Observation :=
  [event c.base 12 (some (c.state+conn c.q+1488,8)),
   event c.base 13,
   event c.base 14,
   event c.base 15]
def yamuxPath (c : Call) : List Observation :=
  [event c.base 16]
def bumpPath (c : Call) : List Observation :=
  [event c.base 17,
   event c.base 18 (some (c.state+conn c.q+1488,8))]
def allocatePath (c : Call) : List Observation :=
  [event c.base 19 (some (c.frame+56,8)),
   event c.base 20,
   event c.base 21 (some (c.frame+64,8)),
   event c.base 22,
   event c.base 23,
   event c.base 24]
def inspectPath (c : Call) : List Observation :=
  [event c.base 25 (some (c.frame+72,8)),
   event c.base 26]
def configurePath (c : Call) : List Observation :=
  [event c.base 27 (some (c.frame+16,8)),
   event c.base 28 (some (c.frame+24,8)),
   event c.base 29 (some (c.frame+48,8)),
   event c.base 30,
   event c.base 31,
   event c.base 32 (some (c.state+slot c.q+24,8))]
def sendPath (c : Call) : List Observation :=
  [event c.base 33 (some (c.request+8,8)),
   event c.base 34 (some (c.state+slot c.q+352,8)),
   event c.base 35 (some (c.request+16,8)),
   event c.base 36 (some (c.state+slot c.q+48,8)),
   event c.base 37 (some (c.request+24,8)),
   event c.base 38 (some (c.state+slot c.q+288,8)),
   event c.base 39 (some (c.request+32,8)),
   event c.base 40 (some (c.state+slot c.q+296,8)),
   event c.base 41,
   event c.base 42 (some (c.frame+56,8)),
   event c.base 43,
   event c.base 44,
   event c.base 45,
   event c.base 46]
def checkHeaderPath (c : Call) : List Observation :=
  [event c.base 47]
def proposePath (c : Call) : List Observation :=
  [event c.base 48 (some (c.frame+16,8)),
   event c.base 49,
   event c.base 50]
def checkProposalPath (c : Call) : List Observation :=
  [event c.base 51]
def successPath (c : Call) : List Observation :=
  [event c.base 52 (some (c.frame+48,8)),
   event c.base 53]
def cleanupPath (c : Call) : List Observation :=
  [event c.base 54 (some (c.frame+16,8)),
   event c.base 55 (some (c.frame+48,8)),
   event c.base 56,
   event c.base 57 (some (c.frame+24,8)),
   event c.base 58 (some (c.request,8)),
   event c.base 59 (some (c.frame+80,8)),
   event c.base 60,
   event c.base 61 (some (c.frame+56,8)),
   event c.base 62 (some (c.frame+104,8)),
   event c.base 63 (some (c.state+slot c.q+288,8)),
   event c.base 64 (some (c.frame+64,8)),
   event c.base 65,
   event c.base 66 (some (c.frame+88,8))]
def fieldsPath (c : Call) : List Observation :=
  [event c.base 67,
   event c.base 68 (some (c.state+conn c.q+1520,8)),
   event c.base 69 (some (c.frame+72,8)),
   event c.base 70 (some (c.state+conn c.q+1528,8)),
   event c.base 71 (some (c.frame+160,8)),
   event c.base 72 (some (c.state+conn c.q+1544,8)),
   event c.base 73 (some (c.frame+168,8)),
   event c.base 74 (some (c.state+conn c.q+1464,8)),
   event c.base 75 (some (c.frame+176,8))]
def linksPath (c : Call) : List Observation :=
  [event c.base 76 (some (c.state+slot c.q+24,8)),
   event c.base 77 (some (c.frame+112,8)),
   event c.base 78 (some (c.state+slot c.q+96,8)),
   event c.base 79 (some (c.frame+120,8)),
   event c.base 80 (some (c.state+slot c.q+104,8)),
   event c.base 81 (some (c.frame+128,8)),
   event c.base 82 (some (c.state+slot c.q,8)),
   event c.base 83,
   event c.base 84,
   event c.base 85 (some (c.frame+136,8)),
   event c.base 86 (some (c.state+slot c.q+112,8)),
   event c.base 87 (some (c.frame+144,8)),
   event c.base 88,
   event c.base 89 (some (c.frame+152,8)),
   event c.base 90,
   event c.base 91]
def successorPath (c : Call) : List Observation :=
  [event c.base 92 (some (c.state+1312,8)),
   event c.base 93,
   event c.base 94,
   event c.base 95,
   event c.base 96]
def retirePath (c : Call) : List Observation :=
  [event c.base 97 (some (c.frame+96,8)),
   event c.base 98,
   event c.base 99]
def returnedPath (c : Call) : List Observation :=
  [event c.base 100]
def unusedPath (c : Call) : List Observation :=
  [event c.base 101 (some (c.frame+16,8)),
   event c.base 102 (some (c.frame+24,8)),
   event c.base 103,
   event c.base 104]
def clearPath (c : Call) : List Observation :=
  [event c.base 105]
def finishPath (c : Call) : List Observation :=
  [event c.base 106 (some (c.frame+32,8)),
   event c.base 107 (some (c.actions,8)),
   event c.base 108,
   event c.base 109 (some (c.frame+8,8)),
   event c.base 110,
   event c.base 111]

inductive Block where
  | code (path : List Observation)
  | alloc | greet | offer | dispose | drop

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code path => Segment c.base c.caller u path v
  | .alloc => StreamNew.RISCV64.Boundary c.alloc p u ∧ StreamNew.RISCV64.Run c.alloc p u v
  | .greet => StreamMsOut.RISCV64.Boundary c.greet p u ∧ StreamMsOut.RISCV64.Run c.greet u v
  | .offer => StreamPropose.RISCV64.Boundary c.offer p u ∧ StreamPropose.RISCV64.Run c.offer u v
  | .dispose => StreamFree.RISCV64.Boundary c.dispose p u ∧ StreamFree.RISCV64.Run c.dispose p u v
  | .drop => HeapFree.RISCV64.Boundary c.drop p u ∧ HeapFree.RISCV64.Run c.drop u v

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece c p u w k ∧ Chain c p w v ks

def failure (c : Call) : List Block := [.code (clearPath c), .code (finishPath c)]
def cleanupRoute (c : Call) : List Block :=
  [.code (cleanupPath c), .code (fieldsPath c), .code (linksPath c)] ++
  (if c.q.table.head = -1 then [] else [.code (successorPath c)]) ++
  [.code (retirePath c), .dispose, .code (returnedPath c)] ++ failure c

def proposalRoute (c : Call) : List Block :=
  .code (proposePath c) :: .offer :: .code (checkProposalPath c) ::
    (if StreamPropose.status c.q.offer ≠ 0 then cleanupRoute c
      else [.code (successPath c),.code (finishPath c)])

def selectedRoute (c : Call) : List Block :=
  .code (configurePath c) :: .code (sendPath c) :: .greet :: .code (checkHeaderPath c) ::
    (if StreamMsOut.status (hello c.q) ≠ 0 then cleanupRoute c else proposalRoute c)

def route (c : Call) : List Block :=
  [.code (savePath c)] ++
  (if quic c.q then [] else [.code (muxPath c)] ++ (if yamux c.q then [.code (yamuxPath c)] else []) ++ [.code (bumpPath c)]) ++
  [.code (allocatePath c), .alloc, .code (inspectPath c)] ++
  (if slot c.q = 0 then .code (unusedPath c) :: .drop :: failure c else selectedRoute c)

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.StreamOpen.RISCV64
