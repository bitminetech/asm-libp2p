import Models.ScoreDecayRISCV64Trace
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  stack : Address
  caller : Address
  q : Request
  v : Store

def saved : Register → Bool
  | .x9 | .x18 | .x19 | .x20 | .x21 | .x22 => true
  | _ => false

def volatile (r : Register) := (r == .x1 || r == .x2 || saved r ||
  (Decay.RISCV64.volatile r && !(r == .fcsr || r == .mstatus)))

def Total (s : Machine) := ∀ r, (Decay.RISCV64.projectReg s r).isSome = true

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t
  total : Total s → Total t
  control : Decay.RISCV64.Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-64
def Call.localMem (c : Call) : Region := ⟨c.frame,64⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ (∃ i < 2, a = address c.caller i) ∨
  (⟨decayBase c.base, Decay.RISCV64.executableExtent⟩ : Region).Contains a
def Call.localWord (c : Call) (a : Address) :=
  ∃ i, i % 8 = 0 ∧ i+8 ≤ 64 ∧ a = c.frame+word i
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ ∃ i, Fits c.q i ∧ a = c.state+word i
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.stateMem.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.localMem.Contains a ∨ ∃ j, Slot c.q j ∧ ∃ i < 8, a = address (c.state+word j.counter) i
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧ c.writable a
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?


def view (c : Call) (p : Mapping) (s : Machine) : Store := fun n => loadWord p s (c.state+word n)
def Call.invoke (c : Call) (e : Edge) (j : Job) : Decay.RISCV64.Call :=
  ⟨decayBase c.base,resume c.base e,c.state+word j.counter,c.state+word j.factor,c.state+976⟩
def Args (c : Call) (t : Machine) (e : Edge) (j : Job) :=
  t.regs.get? .PC = some (decayBase c.base) ∧ t.regs.get? .x1 = some (resume c.base e) ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some (c.state+word j.counter) ∧
  t.regs.get? .x11 = some (c.state+word j.factor) ∧ t.regs.get? .x12 = some (c.state+976)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 64 ≤ c.stack.toNat
  stateValid : c.stateMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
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


  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  total : Total s
  fields : Snapshot c.q c.v (view c p s)
  evenChild : (decayBase c.base).toNat % 2 = 0
  loader : ∀ e : Edge, e.ok c.q → ∀ j ∈ e.work c.q, ∀ t, Stable p s t →
    Delta p c.edits s t → Args c t e j → Total t → Decay.RISCV64.Entry (c.invoke e j) p t

structure Child (c : Call) (p : Mapping) (e : Edge) (j : Job) (v : Store) (t u : Machine) : Prop where
  entry : Decay.RISCV64.Entry (c.invoke e j) p t
  counter : view c p t j.counter = v j.counter
  factor : view c p t j.factor = v j.factor
  threshold : view c p t 976 = v 976
  run : Decay.RISCV64.Run (c.invoke e j) p t u

def Piece (c : Call) (p : Mapping) (e : Edge) (v : Store) (t u : Machine) : Prop :=
  ∃ m, Segment c.base c.caller t (traceAt c.base c.state c.frame c.q e) m ∧
    match e.work c.q with
    | [] => m = u
    | [j] => Child c p e j v m u
    | _ => False

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  Chain c.q decay (Piece c p) c.v s t (route c.q)

def Preserved (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ ∀ r, saved r = true → t.regs.get? r = s.regs.get? r


end Libp2p.ScoreDecay.RISCV64
