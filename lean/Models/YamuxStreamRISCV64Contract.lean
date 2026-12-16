import Requirements.StreamNewRISCV64Equal
import Requirements.MuxFindRISCV64Equal
import Requirements.MuxRstRISCV64Equal
import Models.YamuxStreamRISCV64
import Requirements.YamuxStream
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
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
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.stream.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,24⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,8⟩
def Call.row (c : Call) := c.state+StreamNew.slot c.q.stream
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.actions ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.stream.extent) ∧ a = c.state+word i
def Call.extra (c : Call) : Region := ⟨c.frame-80,80⟩
def Call.scratch (c : Call) (a : Address) := c.localMem.Contains a ∨ c.extra.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.actionMem.Contains a ∨ c.extra.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request) (c.frame+32) c.actions
def connected (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+64) (c.state+conn c.q)
def preparedQuery (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (connected c p s) (c.frame+40) c.q.stream.head)
    (c.frame+48) c.q.stream.wire) (c.frame+56) c.q.side
def found (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (preparedQuery c p s) c.actions (lookup c.q c.q.side)
def switched (c : Call) (p : Mapping) (s : Machine) := storeWord p (found c p s) (c.frame+56) 0
def incremented (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (found c p s) (c.frame+72) (c.q.backlog+1)
def creating (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (incremented c p s) (c.frame+40) (conn c.q)
def createCall (c : Call) : StreamNew.RISCV64.Call :=
  ⟨c.base-1888,c.state,c.frame+40,c.actions,c.frame,c.base+176,c.q.stream⟩
def resetCall (c : Call) : MuxRst.RISCV64.Call :=
  ⟨c.base-768,c.state+conn c.q+1632,c.frame+48,c.base+236,c.q.resets,c.q.stream.wire.setWidth 32⟩
def created (c : Call) (p : Mapping) (s : Machine) :=
  StreamNew.RISCV64.result (createCall c) p (creating c p s)
def storeShort (p : Mapping) (s : Machine) (a : Word) (v : BitVec 32) :=
  MuxRst.RISCV64.patchU32 s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (storeShort p) c.state c.actions c.q s
def Args (c : Call) (t : Machine) (pc lr x y z : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some x ∧ t.regs.get? .x11 = some y ∧ t.regs.get? .x12 = some z

def FindEntry (c : Call) (p : Mapping) (x : Machine) (back side : Word) :=
  MuxFind.RISCV64.Boundary p x (c.base-848) c.state (c.frame+40) c.actions (c.base+back) (query c.q side)

def ResetInput (c : Call) (p : Mapping) (s t : Machine) :=
  (256 ≤ c.q.backlog.toNat ∧ t.mem = (found c p s).mem) ∨
  (c.q.backlog.toNat < 256 ∧ StreamNew.slot c.q.stream = 0 ∧ t.mem = (created c p s).mem)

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
  space : 160 ≤ c.stack.toNat
  extraValid : c.extra.Valid
  extraApart : ∀ a, c.extra.Contains a → ¬c.stateMem.Contains a ∧ ¬c.actionMem.Contains a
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
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  findEven : (c.base-848).toNat % 2 = 0
  makeEven : (c.base-1888).toNat % 2 = 0
  resetEven : (c.base-768).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  firstEntry : ∀ t, Stable p s t →
    Args c t (c.base-848) (c.base+64) c.state (c.frame+40) c.actions →
    t.mem = (preparedQuery c p s).mem → FindEntry c p t 64 c.q.side
  otherEntry : c.q.side ≠ 0 → lookup c.q c.q.side = 0 → ∀ t, Stable p s t →
    Args c t (c.base-848) (c.base+100) c.state (c.frame+40) c.actions →
    t.mem = (switched c p s).mem → FindEntry c p t 100 0
  makeEntry : c.q.side = 0 → lookup c.q c.q.side = 0 → peerID c.q = true →
    c.q.backlog.toNat < 256 → ∀ t, Stable p s t →
    Args c t (c.base-1888) (c.base+176) c.state (c.frame+40) c.actions →
    t.mem = (creating c p s).mem → StreamNew.RISCV64.Boundary (createCall c) p t
  resetEntry : c.q.side = 0 → lookup c.q c.q.side = 0 → peerID c.q = true →
    ∀ t, Stable p s t → t.regs.get? .PC = some (c.base-768) →
    t.regs.get? .x1 = some (c.base+236) → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x10 = some (c.state+conn c.q+1632) → t.regs.get? .x11 = some (c.frame+48) →
    ResetInput c p s t → MuxRst.RISCV64.Entry (resetCall c) p t

def event (base : Address) (i : Fin 66) (data : Option (Address × Nat) := none) : Observation :=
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

def firstPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5 (some (c.request,8)),
   event c.base 6,
   event c.base 7 (some (c.frame+64,8)),
   event c.base 8 (some (c.state+conn c.q+1520,8)),
   event c.base 9 (some (c.frame+40,8)),
   event c.base 10 (some (c.request+8,8)),
   event c.base 11 (some (c.frame+48,8)),
   event c.base 12 (some (c.request+16,8)),
   event c.base 13 (some (c.frame+56,8)),
   event c.base 14,
   event c.base 15]

def branchPath (c : Call) : List Observation :=
  [event c.base 16 (some (c.frame+32,8)),
   event c.base 17 (some (c.actions,8)),
   event c.base 18 (some (c.frame+56,8)),
   event c.base 19]

def checkPath (c : Call) : List Observation :=
  [event c.base 20]

def otherPath (c : Call) : List Observation :=
  [event c.base 21 (some (c.frame+56,8)),
   event c.base 22 (some (c.frame+16,8)),
   event c.base 23,
   event c.base 24]

def resumeOtherPath (c : Call) : List Observation :=
  [event c.base 25]

def duplicatePath (c : Call) : List Observation :=
  [event c.base 26]

def parityPath (c : Call) : List Observation :=
  [event c.base 27 (some (c.frame+64,8)),
   event c.base 28 (some (c.state+conn c.q+8,8)),
   event c.base 29 (some (c.frame+48,8)),
   event c.base 30,
   event c.base 31,
   event c.base 32]

def backlogPath (c : Call) : List Observation :=
  [event c.base 33 (some (c.state+conn c.q+1536,8)),
   event c.base 34,
   event c.base 35]

def makePath (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37 (some (c.frame+72,8)),
   event c.base 38 (some (c.frame+16,8)),
   event c.base 39 (some (c.frame+24,8)),
   event c.base 40 (some (c.request,8)),
   event c.base 41 (some (c.frame+40,8)),
   event c.base 42,
   event c.base 43]

def testNewPath (c : Call) : List Observation :=
  [event c.base 44 (some (c.frame+32,8)),
   event c.base 45 (some (c.actions,8)),
   event c.base 46]

def ackPath (c : Call) : List Observation :=
  [event c.base 47 (some (c.frame+16,8)),
   event c.base 48,
   event c.base 49,
   event c.base 50 (some (c.state+StreamNew.slot c.q.stream+24,8)),
   event c.base 51 (some (c.frame+64,8)),
   event c.base 52 (some (c.frame+72,8)),
   event c.base 53 (some (c.state+conn c.q+1536,8)),
   event c.base 54]

def resetPath (c : Call) : List Observation :=
  [event c.base 55 (some (c.frame+64,8)),
   event c.base 56,
   event c.base 57,
   event c.base 58]

def resumeResetPath (c : Call) : List Observation :=
  [event c.base 59]

def rejectPath (c : Call) : List Observation :=
  [event c.base 60,
   event c.base 61 (some (c.actions,8))]

def exitPath (c : Call) : List Observation :=
  [event c.base 62,
   event c.base 63 (some (c.frame,8)),
   event c.base 64,
   event c.base 65]


inductive Block where
  | code (path : List Observation)
  | find (back side : Word)
  | create
  | reset

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code xs => Segment c.base c.caller u xs v
  | .find back side => FindEntry c p u back side ∧
      MuxFind.RISCV64.Run u v (c.base-848) c.state (c.frame+40) c.actions (c.base+back) (query c.q side)
  | .create => StreamNew.RISCV64.Boundary (createCall c) p u ∧
      StreamNew.RISCV64.Run (createCall c) p u v
  | .reset => MuxRst.RISCV64.Entry (resetCall c) p u ∧ MuxRst.RISCV64.Run (resetCall c) u v

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece c p u w k ∧ Chain c p w v ks

def finish (c : Call) : List Block := [.code (exitPath c)]
def rejected (c : Call) : List Block := .code (rejectPath c) :: finish c
def queued (c : Call) : List Block := .code (resetPath c) :: .reset :: .code (resumeResetPath c) :: finish c
def opened (c : Call) : List Block := .code (makePath c) :: .create :: .code (testNewPath c) ::
  if StreamNew.slot c.q.stream = 0 then queued c else .code (ackPath c) :: finish c
def admitted (c : Call) : List Block := .code (backlogPath c) ::
  if 256 ≤ c.q.backlog.toNat then queued c else opened c
def uniqueSyn (c : Call) : List Block := .code (parityPath c) ::
  if peerID c.q then admitted c else rejected c
def incoming (c : Call) : List Block := .code (duplicatePath c) ::
  if lookup c.q c.q.side = 0 then uniqueSyn c else rejected c
def ordinary (c : Call) : List Block := .code (checkPath c) ::
  if lookup c.q c.q.side = 0 then .code (otherPath c) :: .find 100 0 :: .code (resumeOtherPath c) :: finish c else finish c
def route (c : Call) : List Block := .code (firstPath c) :: .find 64 c.q.side :: .code (branchPath c) ::
  if c.q.side = 0 then incoming c else ordinary c

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.YamuxStream.RISCV64
