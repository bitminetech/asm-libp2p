import Requirements.MeshAddRISCV64Equal
import Models.AddFromListRISCV64
import Requirements.AddFromList
noncomputable section
namespace Libp2p.AddFromList.RISCV64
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
  list : Address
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
def Call.frame (c : Call) := c.stack-112
def Call.localMem (c : Call) : Region := ⟨c.frame,112⟩
def Call.input (c : Call) := c.frame+48
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.size⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,24⟩
def Call.listMem (c : Call) : Region := ⟨c.list,4*c.q.rows.length⟩
def Call.inner (c : Call) (x : Entry) : MeshAdd.RISCV64.Call :=
  ⟨c.base-22640,c.state,c.input,c.frame,c.base+76,x⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ c.listMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨
  a = c.frame+8 ∨
  a = c.frame+16 ∨
  a = c.frame+24 ∨
  a = c.frame+32 ∨
  a = c.frame+48 ∨
  a = c.frame+56 ∨
  a = c.frame+64
def Call.edits (c : Call) (a : Address) := ∃ x ∈ c.q.rows, (c.inner x).owned a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16)) ∨
  (n = 4 ∧ ∀ i < 4, c.listMem.Contains (address a i))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def peer (p : Mapping) (s : Machine) (a : Word) : Word := (mappedBytes (p.view s) a 4).zeroExtend 64
def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.request
def submit (c : Call) (p : Mapping) (x : Entry) := MeshAdd.RISCV64.result (c.inner x) p
def after (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  submit c p x (prepare (storeWord p) c.frame a x xs m)
def finish (c : Call) (p : Mapping) := reference (storeWord p) (submit c p) c.frame
def result (c : Call) (p : Mapping) (s : Machine) := finish c p c.list c.q.rows (spills c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) :
    Address → List Entry → Machine → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    (∀ i < 4, c.listMem.Contains (address a i)) ∧ a.toNat % 4 = 0 ∧
    (∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base-22640) →
      t.regs.get? .x1 = some (c.base+76) → t.regs.get? .x2 = some c.frame →
      t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
      t.mem = (prepare (storeWord p) c.frame a x xs m).mem →
      MeshAdd.RISCV64.Boundary (c.inner x) p t) ∧
    RowsAt c p s (a+4) xs (after c p a x xs m)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  listPtr : s.regs.get? .x12 = some c.list
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 192 ≤ c.stack.toNat
  heapValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  listValid : c.listMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  requestAligned : c.request.toNat % 8 = 0
  listAligned : c.list.toNat % 4 = 0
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
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, (∃ i : Fin 48, a = address c.frame i.val) → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-22640).toNat % 2 = 0
  extent : 22640 ≤ c.base.toNat ∧ c.base.toNat + 108 ≤ 2^64
  header : Header (loadWord p s) c.request c.q
  slots : Peers (peer p s) c.list c.q.rows
  rows : RowsAt c p s c.list c.q.rows (spills c p s)

def event (base : Address) (i : Fin 27) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4 (some (c.request+8,8))]
def invoke (c : Call) (a : Address) : List Observation :=
  [event c.base 5,
   event c.base 6 (some (a,4)),
   event c.base 7,
   event c.base 8,
   event c.base 9 (some (c.frame+24,8)),
   event c.base 10 (some (c.frame+32,8)),
   event c.base 11 (some (c.frame+48,8)),
   event c.base 12 (some (c.request,8)),
   event c.base 13 (some (c.frame+56,8)),
   event c.base 14 (some (c.request+16,8)),
   event c.base 15 (some (c.frame+64,8)),
   event c.base 16 (some (c.frame+8,8)),
   event c.base 17,
   event c.base 18]
def resumeTrace (c : Call) : List Observation :=
  [event c.base 19 (some (c.frame+24,8)),
   event c.base 20 (some (c.frame+32,8)),
   event c.base 21 (some (c.frame+16,8)),
   event c.base 22]
def epilogue (c : Call) : List Observation :=
  [event c.base 5,
   event c.base 23,
   event c.base 24 (some (c.frame,8)),
   event c.base 25,
   event c.base 26]

def schedule (c : Call) : Address → List Entry → List Observation
  | _, [] => epilogue c
  | a, x::xs => invoke c a ++ MeshAdd.RISCV64.events (c.inner x) ++ resumeTrace c ++
    schedule c (a+4) xs
def events (c : Call) := initial c ++ schedule c c.list c.q.rows

def Loop (c : Call) (p : Mapping) :
    Address → List Entry → Machine → Machine → Prop
  | _, [], t, u => Segment c.base c.caller t (epilogue c) u
  | a, x::xs, t, u => ∃ v y z,
    Segment c.base c.caller t (invoke c a) v ∧ MeshAdd.RISCV64.Run (c.inner x) p v y ∧
    Segment c.base c.caller y (resumeTrace c) z ∧ Loop c p (a+4) xs z u

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ v, Segment c.base c.caller s (initial c) v ∧ Loop c p c.list c.q.rows v t

end Libp2p.AddFromList.RISCV64
