import Requirements.GSSendExtRISCV64Equal
import Requirements.GSSendSubRISCV64Equal
import Models.GossipOutReadyRISCV64
import Requirements.GossipOutReady
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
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
def Call.frame (c : Call) := c.stack-128
def Call.localMem (c : Call) : Region := ⟨c.frame,128⟩
def Call.input (c : Call) := c.frame+48
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.size⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,40⟩
def Call.inner (c : Call) (x : Entry) : GSSendSub.RISCV64.Call :=
  ⟨c.base-2752,c.state,c.input,c.frame,c.base+172,x.sub⟩
def Call.ext (c : Call) : GSSendExt.RISCV64.Call :=
  ⟨c.base+31568,c.state,c.input,c.frame,c.base+60,c.q.ext⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨
  a = c.frame+8 ∨
  a = c.frame+16 ∨
  a = c.frame+24 ∨
  a = c.frame+32 ∨
  a = c.frame+48 ∨
  a = c.frame+88 ∨
  a = c.frame+96 ∨
  a = c.frame+104 ∨
  a = c.frame+112 ∨
  a = c.frame+120 ∨ a = c.state+c.q.peer+72
def Call.edits (c : Call) (a : Address) :=
  (∃ i < 8, a = address (c.state+c.q.peer+72) i) ∨
  (advertise c.q ≠ 0 ∧ c.ext.full a) ∨ ∃ x ∈ c.q.rows, (c.inner x).full a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16 ∨
    a = c.request+24 ∨ a = c.request+32 ∨ (∃ x ∈ c.q.rows, a = c.state+x.sub.topic ∨ a = c.state+x.sub.topic+8))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.request
def submit (c : Call) (p : Mapping) (x : Entry) := GSSendSub.RISCV64.result (c.inner x) p
def marked (c : Call) (p : Mapping) (s : Machine) :=
  mark (storeWord p) c.state c.frame c.q (spills c p s)
def started (c : Call) (p : Mapping) (s : Machine) :=
  let n := marked c p s
  if advertise c.q = 0 then n else GSSendExt.RISCV64.result c.ext p n
def checked (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  prepare (storeWord p) c.frame a x xs m
def after (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  let n := checked c p a x xs m
  if decision x = 0 then n else submit c p x n
def finish (c : Call) (p : Mapping) := scan (storeWord p) (submit c p) c.frame
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (GSSendExt.RISCV64.result c.ext p) (submit c p)
    c.state c.frame c.q (spills c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) :
    Address → List Entry → Machine → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    loadWord p m (c.state+a) = GSSendSub.flag x.used ∧ loadWord p m (c.state+a+8) = x.sub.flags ∧
    (decision x ≠ 0 → ∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base-2752) →
      t.regs.get? .x1 = some (c.base+172) → t.regs.get? .x2 = some c.frame →
      t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
      t.mem = (checked c p a x xs m).mem →
      GSSendSub.RISCV64.Boundary (c.inner x) p t) ∧
    RowsAt c p s (a+456) xs (after c p a x xs m)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 192 ≤ c.stack.toNat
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


  reserved : ∀ a, (∃ i : Fin 48, a = address c.frame i.val) → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-2752).toNat % 2 = 0
  probeEven : (c.base+31568).toNat % 2 = 0
  extent : 2752 ≤ c.base.toNat ∧ c.base.toNat + 31700 ≤ 2^64
  header : Header (loadWord p s) c.request c.q
  flags : loadWord p s (c.state+c.q.peer+72) = c.q.flags
  extension : advertise c.q ≠ 0 → ∀ t : Machine, Stable p s t →
    t.regs.get? .PC = some (c.base+31568) → t.regs.get? .x1 = some (c.base+60) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.state →
    t.regs.get? .x11 = some c.input → t.mem = (marked c p s).mem →
    GSSendExt.RISCV64.Boundary c.ext p t
  rows : RowsAt c p s c.q.start c.q.rows (started c p s)

def event (base : Address) (i : Fin 51) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 4 (some (c.request+16,8)),
   event c.base 5 (some (c.frame+88,8)),
   event c.base 6,
   event c.base 7 (some (c.state+c.q.peer+72,8)),
   event c.base 8 (some (c.request+24,8)),
   event c.base 9,
   event c.base 10 (some (c.state+c.q.peer+72,8)),
   event c.base 11 (some (c.request+32,8)),
   event c.base 12]
def extensionTrace (c : Call) : List Observation :=
  [event c.base 13,
   event c.base 14]
def enter (c : Call) : List Observation :=
  [event c.base 15 (some (c.frame+16,8)),
   event c.base 16 (some (c.request+8,8)),
   event c.base 17 (some (c.request,8))]
def invoke (c : Call) (a : Word) : List Observation :=
  [event c.base 18,
   event c.base 19 (some (c.frame+96,8)),
   event c.base 20 (some (c.frame+8,8)),
   event c.base 21,
   event c.base 22,
   event c.base 23,
   event c.base 24 (some (c.frame+24,8)),
   event c.base 25 (some (c.frame+32,8)),
   event c.base 26 (some (c.request+16,8)),
   event c.base 27 (some (c.frame+88,8)),
   event c.base 28,
   event c.base 29 (some (c.frame+104,8)),
   event c.base 30 (some (c.state+a,8)),
   event c.base 31 (some (c.state+a+8,8)),
   event c.base 32,
   event c.base 33,
   event c.base 34 (some (c.frame+112,8)),
   event c.base 35,
   event c.base 36,
   event c.base 37 (some (c.frame+120,8)),
   event c.base 38,
   event c.base 39]
def dispatch (c : Call) : List Observation :=
  [event c.base 40 (some (c.frame+8,8)),
   event c.base 41,
   event c.base 42]
def resumeTrace (c : Call) : List Observation :=
  [event c.base 43 (some (c.frame+24,8)),
   event c.base 44 (some (c.frame+32,8)),
   event c.base 45 (some (c.frame+16,8)),
   event c.base 46]
def epilogue (c : Call) : List Observation :=
  [event c.base 18,
   event c.base 47,
   event c.base 48 (some (c.frame,8)),
   event c.base 49,
   event c.base 50]
def schedule (c : Call) : Address → List Entry → List Observation
  | _, [] => epilogue c
  | a, x::xs => invoke c a ++
    (if decision x = 0 then [] else dispatch c ++ GSSendSub.RISCV64.events (c.inner x)) ++
    resumeTrace c ++ schedule c (a+456) xs
def events (c : Call) :=
  initial c ++ (if advertise c.q = 0 then [] else extensionTrace c ++ GSSendExt.RISCV64.events c.ext) ++
    enter c ++ schedule c c.q.start c.q.rows

def Begin (c : Call) (p : Mapping) (v y : Machine) : Prop :=
  if advertise c.q = 0 then v = y else
    ∃ w, Segment c.base c.caller v (extensionTrace c) w ∧ GSSendExt.RISCV64.Run c.ext p w y

def Deliver (c : Call) (p : Mapping) (x : Entry) (v y : Machine) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment c.base c.caller v (dispatch c) w ∧ GSSendSub.RISCV64.Run (c.inner x) p w y
def Loop (c : Call) (p : Mapping) :
    Address → List Entry → Machine → Machine → Prop
  | _, [], t, u => Segment c.base c.caller t (epilogue c) u
  | a, x::xs, t, u => ∃ h y z,
    Segment c.base c.caller t (invoke c a) h ∧ Deliver c p x h y ∧
    Segment c.base c.caller y (resumeTrace c) z ∧ Loop c p (a+456) xs z u

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ t₁ t₂ v, Segment c.base c.caller s (initial c) t₁ ∧ Begin c p t₁ t₂ ∧
    Segment c.base c.caller t₂ (enter c) v ∧ Loop c p c.q.start c.q.rows v t

end Libp2p.GossipOutReady.RISCV64
