import Requirements.StreamFreeRISCV64Equal
import Models.StreamKillRISCV64
import Requirements.StreamKill
noncomputable section
namespace Libp2p.StreamKill.RISCV64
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
def Call.frame (c : Call) := c.stack-16
def Call.localMem (c : Call) : Region := ⟨c.frame,16⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.reset.heap.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,176⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,c.q.failure.extent⟩
def Call.inner (c : Call) : StreamFree.RISCV64.Call :=
  ⟨c.base-304,c.state,c.request,c.frame,c.base+164,c.q.free⟩
def Call.dest (c : Call) := c.actions + cursor c.q
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨
    (¬room c.q < 24 ∧ (a = c.actions+16 ∨ a = c.dest ∨ a = c.dest+8 ∨ a = c.dest+16)) ∨
    (¬room c.q < 32 ∧ a = c.dest+24)
def Call.edits (c : Call) (a : Address) := c.actionMem.Contains a ∨ c.inner.owned a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.field (c : Call) (a : Address) :=
  a = c.request ∨
  a = c.request+160 ∨
  a = c.request+168 ∨
  a = c.state+slot c.q+24 ∨
  a = c.state+slot c.q+32 ∨
  a = c.state+slot c.q+352 ∨
  a = c.state+slot c.q+48 ∨
  a = c.actions ∨
  a = c.actions+8 ∨
  a = c.actions+16
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.frame ∨ c.field a)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) := storeWord p s c.frame c.caller
def pending (c : Call) (p : Mapping) (s : Machine) :=
  emit (storeWord p) c.actions c.q (spills c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  StreamFree.RISCV64.result c.inner p (pending c p s)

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
  space : 16 ≤ c.stack.toNat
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
  fieldApart : ∀ a, c.field a → ∀ i < 8, ∀ b, c.localMem.Contains b →
    p.physical (address a i) ≠ p.physical b
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.inner.owned a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-304).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.actions c.q
  freeEntry : ∀ t : Machine, Stable p s t →
    t.regs.get? .PC = some (c.base-304) → t.regs.get? .x1 = some (c.base+164) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.state →
    t.regs.get? .x11 = some c.request → t.mem = (pending c p s).mem →
    StreamFree.RISCV64.Boundary c.inner p t

def event (base : Address) (i : Fin 44) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 2 (some (c.request,8)),
   event c.base 3,
   event c.base 4 (some (c.state+slot c.q+24,8)),
   event c.base 5 (some (c.state+slot c.q+32,8)),
   event c.base 6 (some (c.actions,8)),
   event c.base 7 (some (c.actions+8,8)),
   event c.base 8 (some (c.actions+16,8)),
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12,
   event c.base 13]
def pathHidden (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15,
   event c.base 40]
def pathClosed (c : Call) : List Observation :=
  [event c.base 14, event c.base 15, event c.base 16, event c.base 17, event c.base 18,
   event c.base 40]
def pathShort (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18,
   event c.base 19,
   event c.base 20,
   event c.base 40]
def pathReset (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18,
   event c.base 19,
   event c.base 20,
   event c.base 21 (some (c.request+160,8)),
   event c.base 22,
   event c.base 23,
   event c.base 35,
   event c.base 36 (some (c.actions+16,8)),
   event c.base 37 (some (c.dest,8)),
   event c.base 38 (some (c.dest+8,8)),
   event c.base 39 (some (c.dest+16,8)),
   event c.base 40]
def pathOther (c : Call) : List Observation :=
  [event c.base 24,
   event c.base 40]
def pathRemote (c : Call) : List Observation :=
  [event c.base 24,
   event c.base 25,
   event c.base 26,
   event c.base 40]
def pathProtocol (c : Call) : List Observation :=
  [event c.base 24,
   event c.base 25,
   event c.base 26,
   event c.base 27 (some (c.state+slot c.q+352,8)),
   event c.base 28,
   event c.base 40]
def pathFull (c : Call) : List Observation :=
  [event c.base 24,
   event c.base 25,
   event c.base 26,
   event c.base 27 (some (c.state+slot c.q+352,8)),
   event c.base 28,
   event c.base 29,
   event c.base 30,
   event c.base 40]
def pathFailed (c : Call) : List Observation :=
  [event c.base 24,
   event c.base 25,
   event c.base 26,
   event c.base 27 (some (c.state+slot c.q+352,8)),
   event c.base 28,
   event c.base 29,
   event c.base 30,
   event c.base 31 (some (c.state+slot c.q+48,8)),
   event c.base 32 (some (c.request+168,8)),
   event c.base 33 (some (c.dest+24,8)),
   event c.base 34,
   event c.base 35,
   event c.base 36 (some (c.actions+16,8)),
   event c.base 37 (some (c.dest,8)),
   event c.base 38 (some (c.dest+8,8)),
   event c.base 39 (some (c.dest+16,8)),
   event c.base 40]
def epilogue (c : Call) : List Observation :=
  [event c.base 41 (some (c.frame,8)),
   event c.base 42,
   event c.base 43]

def suffixPath (c : Call) :=
  if c.q.kind = 3 then
    if flags c.q &&& 128 = 0 then pathHidden c
    else if flags c.q &&& 80 = 80 then pathClosed c
    else if room c.q < 24 then pathShort c else pathReset c
  else if c.q.kind ≠ 0 then pathOther c
  else if flags c.q &&& 1 = 0 then pathRemote c
  else if c.q.target ≠ 3 then pathProtocol c
  else if room c.q < 32 then pathFull c else pathFailed c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v w, Segment c.base c.caller s (initial c) u ∧
    Segment c.base c.caller u (suffixPath c) v ∧ StreamFree.RISCV64.Run c.inner p v w ∧
    Segment c.base c.caller w (epilogue c) t

end Libp2p.StreamKill.RISCV64
