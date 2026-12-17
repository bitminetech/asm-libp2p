import Requirements.StreamRemoteFinRISCV64Equal
import Requirements.StreamKillRISCV64Equal
import Models.MuxEndFrameRISCV64
import Requirements.MuxEndFrame
noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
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
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,192⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,c.q.kill.failure.extent⟩
def Call.inner (c : Call) : StreamKill.RISCV64.Call :=
  ⟨c.base-3648,c.state,c.request,c.actions,c.frame,c.base+84,c.q.kill⟩
def Call.remote (c : Call) : StreamRemoteFin.RISCV64.Call :=
  ⟨c.base-56304,slot c.state c.q,c.actions,c.request+160,c.frame,c.base+76,c.q.fin⟩
def Call.owner (c : Call) := conn c.state c.q
def Call.current (c : Call) := c.owner+1464
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.output (c : Call) (a : Address) := a = c.current
def Call.writable (c : Call) (a : Address) := a = c.frame ∨ c.output a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ (matched c.q ∧ c.inner.owned a) ∨ (finish c.q ∧ c.remote.owned a)
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.field (c : Call) (a : Address) :=
  a = c.request+176 ∨ a = c.request+184 ∨ (c.q.live ≠ 0 ∧ a = c.owner+1480) ∨
    (finish c.q ∧ a = c.request)
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.frame ∨ c.field a)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) := storeWord p s c.frame c.caller
def pending (c : Call) (p : Mapping) (s : Machine) :=
  detach (storeWord p) c.state c.q (spills c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  if matched c.q then StreamKill.RISCV64.result c.inner p (pending c p s) else
  if finish c.q then StreamRemoteFin.RISCV64.result c.remote p (pending c p s) else pending c p s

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
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  targetEven : (c.base-3648).toNat % 2 = 0
  source : Source (loadWord p s) (fun a => mappedBytes (p.view s) a 4) c.state c.q
  inputs : Inputs (loadWord p s) c.state c.request c.q
  currentApart : ∀ a, c.field a → ∀ i < 8, ∀ j < 8,
    p.physical (address a i) ≠ p.physical (address c.current j)
  finEven : (c.base-56304).toNat % 2 = 0
  finEntry : finish c.q → ∀ t : Machine, Stable p s t →
    t.regs.get? .PC = some (c.base-56304) → t.regs.get? .x1 = some (c.base+76) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some (slot c.state c.q) →
    t.regs.get? .x11 = some c.actions → t.regs.get? .x12 = some (c.request+160) →
    t.mem = (pending c p s).mem → StreamRemoteFin.RISCV64.Boundary c.remote p t
  childEntry : matched c.q → ∀ t : Machine, Stable p s t →
    t.regs.get? .PC = some (c.base-3648) → t.regs.get? .x1 = some (c.base+84) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.state →
    t.regs.get? .x11 = some c.request → t.regs.get? .x12 = some c.actions → t.mem = (pending c p s).mem →
    StreamKill.RISCV64.Boundary c.inner p t

def event (base : Address) (i : Fin 25) (data : Option (Address × Nat) := none) : Observation :=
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

def pathDead (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.request+176,8)),
   event c.base 3,
   event c.base 4,
   event c.base 5 (some (c.current,8)),
   event c.base 6 (some (c.request+184,8)),
   event c.base 7]
def pathReset (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.request+176,8)),
   event c.base 3,
   event c.base 4,
   event c.base 5 (some (c.current,8)),
   event c.base 6 (some (c.request+184,8)),
   event c.base 7,
   event c.base 8 (some (c.owner+1480,8)),
   event c.base 9,
   event c.base 10,
   event c.base 20]
def pathPlain (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.request+176,8)),
   event c.base 3,
   event c.base 4,
   event c.base 5 (some (c.current,8)),
   event c.base 6 (some (c.request+184,8)),
   event c.base 7,
   event c.base 8 (some (c.owner+1480,8)),
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12]
def pathFin (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.request+176,8)),
   event c.base 3,
   event c.base 4,
   event c.base 5 (some (c.current,8)),
   event c.base 6 (some (c.request+184,8)),
   event c.base 7,
   event c.base 8 (some (c.owner+1480,8)),
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12,
   event c.base 13 (some (c.request,8)),
   event c.base 14,
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18]
def epilogue (c : Call) : List Observation :=
  [event c.base 21,
   event c.base 22 (some (c.frame,8)),
   event c.base 23,
   event c.base 24]

def route (c : Call) :=
  if c.q.live = 0 then pathDead c
  else if c.q.flags &&& 8 ≠ 0 then pathReset c
  else if c.q.flags &&& 4 = 0 then pathPlain c else pathFin c

def resume (c : Call) := if finish c.q then [event c.base 19] else []

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ v w, Segment c.base c.caller s (route c) v ∧
    (if matched c.q then StreamKill.RISCV64.Boundary c.inner p v ∧
      StreamKill.RISCV64.Run c.inner p v w else
     if finish c.q then StreamRemoteFin.RISCV64.Boundary c.remote p v ∧
      StreamRemoteFin.RISCV64.Run c.remote v w else v = w) ∧
    Segment c.base c.caller w (resume c ++ epilogue c) t

end Libp2p.MuxEndFrame.RISCV64
