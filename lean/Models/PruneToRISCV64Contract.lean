import Requirements.BackoffSecsRISCV64Equal
import Requirements.GSSendPruneRISCV64Equal
import Models.PruneToRISCV64
import Requirements.PruneTo
noncomputable section
namespace Libp2p.PruneTo.RISCV64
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


def Call.arg (c : Call) : Region := ⟨c.input,32⟩
def Call.heap (c : Call) : Region := ⟨c.state,c.q.prune.heap.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-112
def Call.localMem (c : Call) : Region := ⟨c.frame,112⟩


def Call.prune (c : Call) : GSSendPrune.RISCV64.Call :=
  ⟨c.base-4976,c.state,c.frame+32,c.frame,c.base+160,c.q.prune⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.arg.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.prune.full a
def Call.fields (c : Call) (a : Address) :=
  a = c.input ∨
  a = c.input+8 ∨
  a = c.input+16 ∨
  a = c.state+1352 ∨
  a = c.state+1360 ∨
  a = c.state+1328 ∨
  a = c.state+1344 ∨
  a = c.input+24 ∨ a = cell c.state c.q+16
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ ((a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+24) ∨ c.fields a)
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨
  a = c.frame+8 ∨
  a = cell c.state c.q+16 ∨
  a = c.frame+72 ∨
  a = c.frame+80 ∨
  a = c.frame+24 ∨
  a = c.frame+96
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state
def joined (c : Call) (p : Mapping) (s : Machine) :=
  extendBackoff (storeWord p) c.state c.frame c.q (spills c p s)
def convert (c : Call) (p : Mapping) (v : Word) (m : Machine) := storeWord p m (c.frame+96) v
def converted (c : Call) (p : Mapping) (s : Machine) :=
  convert c p (seconds c.q) (joined c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (convert c p) (fun _ => GSSendPrune.RISCV64.result c.prune p)
    c.state c.frame c.q (spills c p s)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 176 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.heap.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.state c.input c.q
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


  reserved : ∀ a, (∃ i : Fin 24, a = address c.frame i.val) → ¬c.prune.full a
  fields : ∀ a, c.fields a → ∀ i < 8, c.heap.Contains (address a i) ∨ c.arg.Contains (address a i)
  cellData : ∀ i < 8, c.heap.Contains (address (cell c.state c.q+16) i)
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-4976).toNat % 2 = 0
  convertEven : (c.base-64).toNat % 2 = 0
  extent : 4976 ≤ c.base.toNat ∧ c.base.toNat + 172 ≤ 2^64
  converter : ∀ t, Stable p s t → t.regs.get? .PC = some (c.base-64) →
    t.regs.get? .x1 = some (c.base+148) → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x10 = some (c.frame+24) → t.regs.get? .x11 = some (c.frame+96) →
    t.mem = (joined c p s).mem → BackoffSecs.RISCV64.Entry p t (c.base-64)
      (c.frame+24) (c.frame+96) (c.base+148)
  send : ∀ t, Stable p s t → t.regs.get? .PC = some (c.base-4976) →
    t.regs.get? .x1 = some (c.base+160) → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some (c.frame+32) →
    t.mem = (converted c p s).mem → GSSendPrune.RISCV64.Boundary c.prune p t

def event (base : Address) (i : Fin 43) (data : Option (Address × Nat) := none) : Observation :=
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
def calculate (c : Call) : List Observation :=
  [event c.base 3 (some (c.input,8)),
   event c.base 4 (some (c.input+8,8)),
   event c.base 5 (some (c.input+16,8)),
   event c.base 6 (some (c.state+1352,8)),
   event c.base 7,
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11 (some (c.state+1360,8)),
   event c.base 12,
   event c.base 13,
   event c.base 14,
   event c.base 15,
   event c.base 16 (some (c.state+1328,8)),
   event c.base 17,
   event c.base 18,
   event c.base 19,
   event c.base 20 (some (c.state+1344,8)),
   event c.base 21,
   event c.base 22 (some (c.input+24,8)),
   event c.base 23 (some (cell c.state c.q+16,8)),
   event c.base 24,
   event c.base 25,
   event c.base 26,
   event c.base 27,
   event c.base 28,
   event c.base 29]
def update (c : Call) : List Observation :=
  [event c.base 30 (some (cell c.state c.q+16,8)),
   event c.base 31 (some (c.frame+72,8)),
   event c.base 32 (some (c.frame+80,8)),
   event c.base 33 (some (c.frame+24,8)),
   event c.base 34,
   event c.base 35,
   event c.base 36]
def middle (c : Call) : List Observation :=
  [event c.base 37 (some (c.frame+8,8)),
   event c.base 38,
   event c.base 39]
def epilogue (c : Call) : List Observation :=
  [event c.base 40 (some (c.frame,8)),
   event c.base 41,
   event c.base 42]

def localTrace (c : Call) := initial c ++ calculate c ++ update c ++ middle c ++ epilogue c
def conversion (c : Call) : List Observation :=
  (BackoffSecs.RISCV64.publicTrace (c.base-64) (c.frame+24) (c.frame+96)).map fun o => ⟨o.pc,o.granules,o.data⟩
def events (c : Call) :=
  initial c ++ calculate c ++ update c ++ conversion c ++ middle c ++
    GSSendPrune.RISCV64.events c.prune ++ epilogue c

def Run (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∃ u v x y, Segment c.base c.caller s (initial c ++ calculate c ++ update c) u ∧
    BackoffSecs.RISCV64.Run p u v (c.base-64) (c.frame+24) (c.frame+96) (c.base+148) ∧
    Segment c.base c.caller v (middle c) x ∧
    GSSendPrune.RISCV64.Run c.prune p x y ∧ Segment c.base c.caller y (epilogue c) t

end Libp2p.PruneTo.RISCV64
