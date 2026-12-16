import Models.McShiftRISCV64
import Requirements.McShift
import Requirements.McDropTailRISCV64Equal

noncomputable section
namespace Libp2p.McShift.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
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
def Call.frame (c : Call) := c.stack-64
def Call.localMem (c : Call) : Region := ⟨c.frame,64⟩
def Call.input (c : Call) := c.frame+24
def Call.count (c : Call) := c.state+1552
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.cfg.extent⟩
def Call.child (c : Call) : Region := ⟨c.frame-32,32⟩
def Call.inner (c : Call) (x : Row) (xs : List Row) : McDropTail.RISCV64.Call :=
  ⟨c.base-35504,c.state,c.input,c.frame,c.base+124,dropRequest c.q.cfg x xs⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨
    a = c.frame+40 ∨ a = c.frame+48 ∨ a = c.frame+56
def Call.edits (c : Call) (a : Address) :=
  (∃ i : Fin 40, a = address c.input i.val) ∨ c.child.Contains a ∨ c.stateMem.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.count ∨ a = c.state+1544 ∨ a = c.state+1400 ∨
    a = c.state+1416 ∨ a = c.state+1392 ∨ a = c.state+808 ∨ a = c.state+1568 ∨
    ∃ x ∈ c.q.rows, a = c.state+offset c.q.cfg x+64 ∨ a = c.state+offset c.q.cfg x+48)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ ∃ x xs, RowValid c.q.cfg x xs ∧ expired c.q.cfg x = true ∧
    let d := c.inner x xs
    (d.readable a n ∨ (n = 8 ∧ d.writable a)) ∨
      d.free.readable a n ∨ d.del.readable a n ∨ (n = 4 ∧ d.del.writable a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state
def save (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p s (c.frame-32+24) (c.base+124)
def free (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s (c.frame-32) c.state) (c.frame-32+8) c.input
def after (c : Call) (p : Mapping) :=
  evict c.q.cfg (storeWord p) (IdxDel.RISCV64.storeCell p) c.state c.input (save c p) (free c p) id
def finish (c : Call) (p : Mapping) :=
  reference c.q.cfg (storeWord p) (IdxDel.RISCV64.storeCell p) c.state c.input (save c p) (free c p) id
def result (c : Call) (p : Mapping) (s : Machine) := finish c p c.q.rows (spills c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) : List Row → Machine → Prop
  | [], m => loadWord p m c.count = 0
  | x :: xs, m =>
    loadWord p m c.count = word (xs.length+1) ∧ Fields (loadWord p m) c.state c.q.cfg ∧
    loadWord p m (c.state+offset c.q.cfg x+64) = x.stamp ∧ x ∈ c.q.rows ∧
    (expired c.q.cfg x = true →
      loadWord p m (c.state+offset c.q.cfg x+48) = x.heap.offset ∧
      (∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base-35504) →
        t.regs.get? .x1 = some (c.base+124) → t.regs.get? .x2 = some c.frame →
        t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
        t.mem = (prepare (storeWord p) c.input c.q.cfg x m).mem →
        McDropTail.RISCV64.Boundary (c.inner x xs) p t) ∧
      (∀ a, (c.inner x xs).owned a → c.edits a) ∧ RowsAt c p s xs (after c p x xs m))

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 96 ≤ c.stack.toNat
  stateValid : c.stateMem.Valid
  childValid : c.child.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, (∃ j : Fin 16, a = address c.frame j.val) → ¬c.edits a
  separate : ∀ a, c.localMem.Contains a → ¬c.stateMem.Contains a ∧ ¬c.child.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  readableAligned : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  inState : ∀ a, c.readable a 8 → ¬c.writable a → ∀ i < 8, c.stateMem.Contains (address a i)
  fields : Fields (loadWord p s) c.state c.q.cfg
  used : loadWord p s c.count = word c.q.rows.length
  rows : RowsAt c p s c.q.rows (spills c p s)
  bodyEven : (c.base-35504).toNat % 2 = 0
  extent : c.base.toNat + 144 ≤ 2^64
  lower : 35504 + 37136 ≤ c.base.toNat
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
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

def event (base : Address) (i : Fin 36) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 2 (some (c.frame+8,8))]

def inspectCount (c : Call) : List Observation :=
  [event c.base 3 (some (c.frame+8,8)),
   event c.base 4 (some (c.count,8)),
   event c.base 5]

def inspectTime (c : Call) (x : Row) : List Observation :=
  [event c.base 6 (some (c.state+1544,8)),
   event c.base 7 (some (c.state+1400,8)),
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12 (some (c.state+1416,8)),
   event c.base 13 (some (c.state+1392,8)),
   event c.base 14,
   event c.base 15,
   event c.base 16,
   event c.base 17 (some (c.state+offset c.q.cfg x+64,8)),
   event c.base 18 (some (c.state+808,8)),
   event c.base 19,
   event c.base 20 (some (c.state+1568,8)),
   event c.base 21]

def invoke (c : Call) (x : Row) : List Observation :=
  [event c.base 22 (some (c.state+offset c.q.cfg x+48,8)),
   event c.base 23,
   event c.base 24 (some (c.frame+24,8)),
   event c.base 25 (some (c.frame+32,8)),
   event c.base 26 (some (c.frame+40,8)),
   event c.base 27 (some (c.frame+48,8)),
   event c.base 28 (some (c.frame+56,8)),
   event c.base 29,
   event c.base 30]

def epilogue (c : Call) : List Observation :=
  [event c.base 32,
   event c.base 33 (some (c.frame,8)),
   event c.base 34,
   event c.base 35]

def schedule (c : Call) : List Row → List Observation
  | [] => inspectCount c ++ epilogue c
  | x :: xs => inspectCount c ++ inspectTime c x ++
    if expired c.q.cfg x then invoke c x ++ McDropTail.RISCV64.events (c.inner x xs)
      ++ [event c.base 31] ++ schedule c xs
    else epilogue c

def events (c : Call) := initial c ++ schedule c c.q.rows

def Loop (c : Call) : List Row → Machine → Machine → Prop
  | [], t, u => ∃ w, Segment c.base c.caller t (inspectCount c) w ∧ Segment c.base c.caller w (epilogue c) u
  | x :: xs, t, u => ∃ v w, Segment c.base c.caller t (inspectCount c) v ∧ Segment c.base c.caller v (inspectTime c x) w ∧
    if expired c.q.cfg x then ∃ a d z, Segment c.base c.caller w (invoke c x) a ∧
      McDropTail.RISCV64.Run (c.inner x xs) a d ∧
      Segment c.base c.caller d [event c.base 31] z ∧ Loop c xs z u
    else Segment c.base c.caller w (epilogue c) u

def Run (c : Call) (s t : Machine) :=
  ∃ v, Segment c.base c.caller s (initial c) v ∧ Loop c c.q.rows v t

end Libp2p.McShift.RISCV64
