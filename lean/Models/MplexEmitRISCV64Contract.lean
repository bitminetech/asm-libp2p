import Models.MplexEmitRISCV64Loan
import Requirements.MplexEmitBoundary
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

abbrev address (a : Word) (n : Nat) := a + word n

structure Call where
  base : Address
  state : Address
  request : Address
  actions : Address
  receipt : Address
  stack : Address
  caller : Address
  q : Request
  initial : Cursor

def volatile : Register → Bool
  | .x8 | .x9 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27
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
def Call.frame (c : Call) := c.stack-224
def Call.localMem (c : Call) : Region := ⟨c.frame,224⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,32⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,span c.q⟩
def Call.receiptMem (c : Call) : Region := ⟨c.receipt,8⟩
def Call.nested (c : Call) : Region := ⟨c.frame-48,48⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  ∃ i, i % 8 = 0 ∧ i+8 ≤ 224 ∧ a = c.frame+word i
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ (∃ i, i % 8 = 0 ∧ i+8 ≤ 8 ∧ a = c.receipt+word i) ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.receiptMem.Contains a ∨ c.actionMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.scratch (c : Call) (x : Word) := c.localMem.Contains x ∨ c.nested.Contains x
def Call.tail (c : Call) (x : Word) := ∃ i, 112 ≤ i ∧ i < 224 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Word) := c.tail x ∨ c.edits x
def Call.working (c : Call) (x : Word) := (∃ i, 144 ≤ i ∧ i < 208 ∧ x = address c.frame i) ∨ c.nested.Contains x ∨ c.stateMem.Contains x ∨ c.actionMem.Contains x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16 ∨ a = c.request+24)) ∨
  (n = 1 ∧ c.localMem.Contains a)
def Call.allowed (c : Call) (a : Address) (n : Nat) := c.readable a n

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def Call.buffers (c : Call) : Addresses := ⟨c.state,c.request,c.actions,c.receipt,c.frame+144⟩
def Call.instanceAt (c : Call) (e : Edge) :=
  context c.base c.frame c.buffers c.q e (resume c.base)

def model (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (spot : Spot) :=
  memory (writer p c.buffers) c.buffers c.q s rs spot

def beforeCall (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (e : Edge) :=
  incoming (writer p c.buffers) c.buffers c.q
    (writeRecords (writer p c.buffers) c.state c.actions c.q s rs) e

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  Chain (Piece p c.base c.frame c.buffers c.q c.caller) s t (route c.q c.initial)

def outcome (c : Call) (p : Mapping) (s : Machine) :=
  result (writer p c.buffers) c.state c.actions c.receipt c.q c.initial s

def PreCall (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (e : Edge)
    (v : Invocation) (u : Machine) :=
  Stable p s u ∧ Agree p c.owned s u ∧ Args v u ∧ packed v (loadWord p u) v.buffers.args ∧
    Agree p c.scratch (beforeCall c p s rs e) u

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  actionPtr : s.regs.get? .x12 = some c.actions
  receiptPtr : s.regs.get? .x13 = some c.receipt
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  zero : c.initial.used = 0
  valid : Valid c.q c.initial
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 272 ≤ c.stack.toNat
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
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t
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
  stackByte : ∀ t, Stable p s t → ∀ a, c.localMem.Contains a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  writeByte : ∀ t, Stable p s t → ∀ a, c.actionMem.Contains a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a
  receiptValid : c.receiptMem.Valid
  receiptAligned : c.receipt.toNat % 8 = 0
  receiptApart : ∀ a, c.receiptMem.Contains a → ¬c.stateMem.Contains a ∧ ¬c.actionMem.Contains a ∧ ¬c.nested.Contains a
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  nestedApart : ∀ a, c.nested.Contains a → ¬c.stateMem.Contains a ∧ ¬c.actionMem.Contains a
  actionApart : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  inputApart : ∀ a, c.requestMem.Contains a → ¬c.owned a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  savedRegisters : ∀ j, j ∈ [Register.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] →
    ∃ v, s.regs.get? j = some v
  view : View (writer p c.buffers) (loadWord p) c.buffers c.q c.initial s
  loader : ∀ rs e job, Prefix c.q c.initial rs e.src → e.ok c.q → e.job c.q = some job →
    ∀ u, PreCall c p s rs e (c.instanceAt e job) u →
      Loaded p (c.instanceAt e job) u ∧ Space p c.working (c.instanceAt e job) u ∧
      Borrowed p c.scratch (c.instanceAt e job) u

end Libp2p.MplexEmit.RISCV64
