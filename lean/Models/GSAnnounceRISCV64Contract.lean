import Requirements.GsReadyRISCV64Equal
import Requirements.GSSendSubRISCV64Equal
import Models.GSAnnounceRISCV64
import Requirements.GSAnnounce
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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
def Call.requestMem (c : Call) : Region := ⟨c.request,48⟩
def Call.inner (c : Call) (x : Entry) : GSSendSub.RISCV64.Call :=
  ⟨c.base-3072,c.state,c.input,c.frame,c.base+116,x⟩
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
  a = c.frame+120
def Call.edits (c : Call) (a : Address) := ∃ x ∈ c.q.rows, (c.inner x).full a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16 ∨
    a = c.request+24 ∨ a = c.request+32 ∨ a = c.request+40)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.request
def submit (c : Call) (p : Mapping) (x : Entry) := GSSendSub.RISCV64.result (c.inner x) p
def probe (c : Call) (p : Mapping) (x : Entry) (m : Machine) :=
  storeWord p m c.input (decision x)
def checked (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  probe c p x (prepare (storeWord p) c.frame a x xs m)
def after (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  let n := checked c p a x xs m
  if decision x = 0 then n else submit c p x n
def finish (c : Call) (p : Mapping) := reference (storeWord p) (probe c p) (submit c p) c.frame
def result (c : Call) (p : Mapping) (s : Machine) := finish c p c.q.start c.q.rows (spills c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) :
    Address → List Entry → Machine → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    (∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base-6880) →
      t.regs.get? .x1 = some (c.base+96) → t.regs.get? .x2 = some c.frame →
      t.regs.get? .x10 = some (c.state+a) → t.regs.get? .x11 = some c.input →
      t.mem = (prepare (storeWord p) c.frame a x xs m).mem →
      GsReady.RISCV64.Entry p t (c.base-6880) (c.state+a) c.input (c.base+96) ∧
      GsReady.RISCV64.peerState p t (c.state+a) = x.push.tag.extractLsb' 32 32 ∧
      GsReady.RISCV64.peerFlags p t (c.state+a) = x.push.flags ∧
      GsReady.RISCV64.peerStream p t (c.state+a) = x.push.outbound) ∧
    (decision x ≠ 0 → ∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base-3072) →
      t.regs.get? .x1 = some (c.base+116) → t.regs.get? .x2 = some c.frame →
      t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
      t.mem = (checked c p a x xs m).mem →
      GSSendSub.RISCV64.Boundary (c.inner x) p t) ∧
    RowsAt c p s (a+184) xs (after c p a x xs m)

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
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, (∃ i : Fin 48, a = address c.frame i.val) → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-3072).toNat % 2 = 0
  probeEven : (c.base-6880).toNat % 2 = 0
  extent : 6880 ≤ c.base.toNat ∧ c.base.toNat + 148 ≤ 2^64
  header : Header (loadWord p s) c.request c.q
  rows : RowsAt c p s c.q.start c.q.rows (spills c p s)

def event (base : Address) (i : Fin 37) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 4 (some (c.request+8,8)),
   event c.base 5 (some (c.request,8))]
def invoke (c : Call) : List Observation :=
  [event c.base 6,
   event c.base 7 (some (c.frame+88,8)),
   event c.base 8 (some (c.frame+8,8)),
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12 (some (c.frame+24,8)),
   event c.base 13 (some (c.frame+32,8)),
   event c.base 14 (some (c.request+16,8)),
   event c.base 15 (some (c.frame+96,8)),
   event c.base 16 (some (c.request+24,8)),
   event c.base 17 (some (c.frame+104,8)),
   event c.base 18 (some (c.request+32,8)),
   event c.base 19 (some (c.frame+112,8)),
   event c.base 20 (some (c.request+40,8)),
   event c.base 21 (some (c.frame+120,8)),
   event c.base 22,
   event c.base 23]
def testTrace (c : Call) : List Observation :=
  [event c.base 24 (some (c.frame+48,8)),
   event c.base 25]
def dispatch (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+8,8)),
   event c.base 27,
   event c.base 28]
def resumeTrace (c : Call) : List Observation :=
  [event c.base 29 (some (c.frame+24,8)),
   event c.base 30 (some (c.frame+32,8)),
   event c.base 31 (some (c.frame+16,8)),
   event c.base 32]
def epilogue (c : Call) : List Observation :=
  [event c.base 6,
   event c.base 33,
   event c.base 34 (some (c.frame,8)),
   event c.base 35,
   event c.base 36]

def probeTrace (c : Call) (a : Address) (x : Entry) :=
  GsReady.RISCV64.publicTrace (c.base-6880) (c.state+a) c.input (accessClass x)
def observeProbe (c : Call) (a : Address) (x : Entry) : List Observation :=
  (probeTrace c a x).map fun o => ⟨o.pc,o.granules,o.data⟩
def schedule (c : Call) : Address → List Entry → List Observation
  | _, [] => epilogue c
  | a, x::xs => invoke c ++ observeProbe c a x ++ testTrace c ++
    (if decision x = 0 then [] else dispatch c ++ GSSendSub.RISCV64.events (c.inner x)) ++
    resumeTrace c ++ schedule c (a+184) xs
def events (c : Call) := initial c ++ schedule c c.q.start c.q.rows

def Deliver (c : Call) (p : Mapping) (x : Entry) (v y : Machine) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment c.base c.caller v (dispatch c) w ∧ GSSendSub.RISCV64.Run (c.inner x) p w y
def Loop (c : Call) (p : Mapping) :
    Address → List Entry → Machine → Machine → Prop
  | _, [], t, u => Segment c.base c.caller t (epilogue c) u
  | a, x::xs, t, u => ∃ v w h y z,
    Segment c.base c.caller t (invoke c) v ∧
    GsReady.RISCV64.Run p v w (c.base-6880) (c.state+a) c.input (c.base+96) ∧
    GsReady.RISCV64.publicTrace (c.base-6880) (c.state+a) c.input
      (GsReady.RISCV64.accessClass p v (c.state+a)) = probeTrace c a x ∧
    Segment c.base c.caller w (testTrace c) h ∧ Deliver c p x h y ∧
    Segment c.base c.caller y (resumeTrace c) z ∧ Loop c p (a+184) xs z u

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ v, Segment c.base c.caller s (initial c) v ∧ Loop c p c.q.start c.q.rows v t

end Libp2p.GSAnnounce.RISCV64
