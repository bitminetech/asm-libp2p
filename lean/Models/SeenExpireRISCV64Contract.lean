import Models.SeenExpireRISCV64
import Requirements.SeenExpire
import Requirements.SeenDropTailRISCV64Equal

noncomputable section
namespace Libp2p.SeenExpire.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  input : Address
  table : Address
  count : Address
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



def Call.arg (c : Call) : Region := ⟨c.input,56⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-48
def Call.localMem (c : Call) : Region := ⟨c.frame,48⟩
def Call.index (c : Call) : Region := ⟨c.state,4*(2*c.q.cfg.capacity)⟩
def Call.entries (c : Call) : Region := ⟨c.table,96*c.q.cfg.capacity⟩
def Call.inner (c : Call) (x : Row) (xs : List Row) : SeenDropTail.RISCV64.Call :=
  ⟨c.base+35600,c.state,c.input,c.table,c.count,c.base+112,dropRequest c.q.cfg x xs⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  (a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32) ∨ a = c.input+8
def Call.edits (c : Call) (a : Address) :=
  (∃ j : Fin 8, a = address (c.input+8) j.val) ∨ (∃ j : Fin 8, a = address c.count j.val) ∨ c.index.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.count ∨ a = c.input+24 ∨ a = c.input+32 ∨
    a = c.input+40 ∨ a = c.input+48 ∨ ∃ i, i+8 ≤ 96*c.q.cfg.capacity ∧ i%8 = 0 ∧ a = c.table + word i)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ ∃ x xs, SeenDropTail.Valid (dropRequest c.q.cfg x xs) ∧
    ((c.inner x xs).inner.readable a n ∨ (n = 4 ∧ (c.inner x xs).inner.writable a))

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) :=
  let m := storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.input
  storeWord p (storeWord p m (c.frame+24) c.table) (c.frame+32) c.count

def after (c : Call) (p : Mapping) :=
  evict c.q.cfg (IdxDel.RISCV64.storeCell p) (storeWord p) id c.state c.input c.count
def finish (c : Call) (p : Mapping) :=
  reference c.q.cfg (IdxDel.RISCV64.storeCell p) (storeWord p) id c.state c.input c.count
def result (c : Call) (p : Mapping) (s : Machine) := finish c p c.q.rows (spills c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) : List Row → Machine → Prop
  | [], m => loadWord p m c.count = 0
  | x :: xs, m =>
    loadWord p m c.count = word (xs.length+1) ∧ Fields (loadWord p m) c.input c.q.cfg ∧
    loadWord p m (timestamp c.table x) = x.stamp ∧
    (expired c.q.cfg x = true →
      (∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base+35600) →
        t.regs.get? .x1 = some (c.base+112) → t.regs.get? .x2 = some c.frame →
        t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
        t.regs.get? .x12 = some c.table → t.regs.get? .x13 = some c.count →
        t.mem = (prepare (storeWord p) c.input x m).mem →
        SeenDropTail.RISCV64.Boundary (c.inner x xs) p t) ∧
      RowsAt c p s xs (after c p x xs m))

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 48 ≤ c.stack.toNat
  tablePtr : s.regs.get? .x12 = some c.table
  countPtr : s.regs.get? .x13 = some c.count
  indexValid : c.index.Valid
  tableValid : c.entries.Valid
  argValid : c.arg.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.localMem.Contains a → ¬c.edits a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  layout : Layout c.q.cfg c.state c.input c.table c.count
  fields : Fields (loadWord p s) c.input c.q.cfg
  used : loadWord p s c.count = word c.q.rows.length
  rows : RowsAt c p s c.q.rows (spills c p s)
  bodyEven : (c.base+35600).toNat % 2 = 0
  extent : c.base.toNat + 35600 + 308 ≤ 2^64
  physical : ∀ a b, c.owned a → (c.entries.Contains b ∨ c.arg.Contains b) →
    p.physical a = p.physical b → a = b
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
  distinct : ∀ a, c.localMem.Contains a → ¬c.arg.Contains a ∧ ¬c.entries.Contains a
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

def event (base : Address) (i : Fin 33) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 4 (some (c.frame+24,8)),
   event c.base 5 (some (c.frame+32,8))]

def inspectCount (c : Call) : List Observation :=
  [event c.base 6 (some (c.frame+8,8)),
   event c.base 7 (some (c.frame+16,8)),
   event c.base 8 (some (c.frame+24,8)),
   event c.base 9 (some (c.frame+32,8)),
   event c.base 10 (some (c.count,8)),
   event c.base 11]

def inspectTime (c : Call) (x : Row) : List Observation :=
  [event c.base 12 (some (c.input+24,8)),
   event c.base 13 (some (c.input+32,8)),
   event c.base 14,
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18,
   event c.base 19,
   event c.base 20,
   event c.base 21 (some (timestamp c.table x,8)),
   event c.base 22 (some (c.input+48,8)),
   event c.base 23,
   event c.base 24 (some (c.input+40,8)),
   event c.base 25]

def invoke (c : Call) : List Observation :=
  [event c.base 26 (some (c.input+8,8)),
   event c.base 27]

def epilogue (c : Call) : List Observation :=
  [event c.base 29,
   event c.base 30 (some (c.frame,8)),
   event c.base 31,
   event c.base 32]


def schedule (c : Call) : List Row → List Observation
  | [] => inspectCount c ++ epilogue c
  | x :: xs => inspectCount c ++ inspectTime c x ++
    if expired c.q.cfg x then invoke c ++ SeenDropTail.RISCV64.events (c.inner x xs)
      ++ [event c.base 28] ++ schedule c xs
    else epilogue c

def events (c : Call) := initial c ++ schedule c c.q.rows

def Loop (c : Call) : List Row → Machine → Machine → Prop
  | [], t, u => ∃ w, Segment c.base c.caller t (inspectCount c) w ∧ Segment c.base c.caller w (epilogue c) u
  | x :: xs, t, u => ∃ v w, Segment c.base c.caller t (inspectCount c) v ∧ Segment c.base c.caller v (inspectTime c x) w ∧
    if expired c.q.cfg x then ∃ a d z, Segment c.base c.caller w (invoke c) a ∧
      SeenDropTail.RISCV64.Run (c.inner x xs) a d ∧
      Segment c.base c.caller d [event c.base 28] z ∧ Loop c xs z u
    else Segment c.base c.caller w (epilogue c) u

def Run (c : Call) (s t : Machine) :=
  ∃ v, Segment c.base c.caller s (initial c) v ∧ Loop c c.q.rows v t

end Libp2p.SeenExpire.RISCV64
