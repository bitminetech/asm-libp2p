import Requirements.GsProposalRISCV64Equal
import Requirements.StreamMsProtoRISCV64Equal
import Requirements.StreamMsOutRISCV64Equal
import Models.GSAllocRISCV64Contract
import Models.IdxDelRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Models.HeapFreeRISCV64Path
import Models.StreamProposeRISCV64
import Requirements.StreamPropose
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  key : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .x1 | .x2 | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t


open StreamQueue (Bytes Clear)
def Call.frame (c : Call) := c.stack - 64
def Call.stream (c : Call) := c.state+word c.q.stream
def Call.selector (c : Call) : GsProposal.RISCV64.Call :=
  ⟨c.base+704,c.state+520,c.stream+304,c.frame+40,c.base+48⟩
def Call.gossip (c : Call) : StreamMsOut.RISCV64.Call :=
  ⟨c.base+272,c.state,c.frame+24,c.frame+40,c.frame,c.base+72,c.q.gossip⟩
def Call.app (c : Call) : StreamMsProto.RISCV64.Call :=
  ⟨c.base+368,c.state,c.frame+24,c.frame,c.base+104,c.q.app⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.writable (c : Call) (a : Address) :=
  a = c.frame+8 ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨ a = c.frame+48
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.key ∨ a = c.stream+288 ∨ a = c.stream+304)
def Call.localBytes (c : Call) (x : Word) := (∃ a, c.writable a ∧ Bytes a 8 x) ∨ Bytes (c.frame+40) 16 x
def Call.child (c : Call) (x : Word) :=
  if c.q.proposals = 0 then c.gossip.owned x else c.app.owned x
def Call.owned (c : Call) (x : Word) := c.localBytes x ∨ c.child x
abbrev Alias := StreamQueue.RISCV64.Alias
abbrev loadWord := GSAlloc.RISCV64.loadWord
abbrev storeWord := StreamQueue.RISCV64.storeWord
def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+8) c.caller
def pair (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (saved c p s) (c.frame+16) c.state) (c.frame+24) (word c.q.stream)
def encoded (c : Call) (p : Mapping) (s : Machine) :=
  let v := GsProposal.proposal c.q.version
  storeWord p (storeWord p (pair c p s) (c.frame+40) v.1) (c.frame+40+8) v.2
def packed (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (encoded c p s) (c.frame+32) 15
def application (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (pair c p s) (c.frame+32) (word c.q.entry)
def result (c : Call) (p : Mapping) (s : Machine) :=
  if c.q.proposals = 0 then StreamMsOut.RISCV64.result c.gossip p (packed c p s)
  else StreamMsProto.RISCV64.result c.app p (application c p s)

def SelectArgs (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .PC = some c.selector.base ∧ t.regs.get? .x1 = some c.selector.stop ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.selector.config ∧
  t.regs.get? .x11 = some c.selector.input ∧ t.regs.get? .x12 = some c.selector.output ∧
  t.mem = (pair c p s).mem
def GossipArgs (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .PC = some c.gossip.base ∧ t.regs.get? .x1 = some c.gossip.caller ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some (c.frame+24) ∧ t.regs.get? .x12 = some (c.frame+40) ∧
  t.mem = (packed c p s).mem
def AppArgs (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .PC = some c.app.base ∧ t.regs.get? .x1 = some c.app.caller ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some (c.frame+24) ∧ t.mem = (application c p s).mem

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  valid : Valid c.q
  data : Inputs (loadWord p s) c.state c.key c.q
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.key
  stateSpan : c.state.toNat + c.q.heap.extent ≤ 2^64
  keySpan : c.key.toNat + 8 ≤ 2^64
  aligned : c.state.toNat % 8 = 0 ∧ c.key.toNat % 8 = 0
  returnPtr : s.regs.get? .x1 = some c.caller
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  stackAligned : c.stack.toNat % 16 = 0
  room : 288 ≤ c.stack.toNat
  access : ∀ a, c.readable a 8 ∨ c.writable a → a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ 2^64
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  upper : c.base.toNat + 816 ≤ 2^64
  selectorEven : c.selector.base.toNat % 2 = 0
  gossipEven : c.gossip.base.toNat % 2 = 0
  appEven : c.app.base.toNat % 2 = 0
  select : c.q.proposals = 0 → ∀ t, SelectArgs c p s t → GsProposal.RISCV64.Entry p c.selector t
  gossip : c.q.proposals = 0 → ∀ t, GossipArgs c p s t → StreamMsOut.RISCV64.Boundary c.gossip p t
  app : c.q.proposals ≠ 0 → ∀ t, AppArgs c p s t → StreamMsProto.RISCV64.Boundary c.app p t
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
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
  keyApart : Clear (Alias p c.localBytes) c.key 8
  listApart : Clear (Alias p c.localBytes) (c.stream+288) 8
  indexApart : Clear (Alias p c.localBytes) (c.stream+304) 8
  flag12Apart : Clear (Alias p c.localBytes) (c.state+520+640) 8
  flag13Apart : Clear (Alias p c.localBytes) (c.state+520+688) 8
  stackApart : ∀ a, c.writable a → ∀ b, c.writable b → a ≠ b →
    Clear (Alias p (Bytes b 8)) a 8
  returnApart : Clear (Alias p c.child) (c.frame+8) 8
  apart : ∀ j < RISCV64.image.length, ¬Alias p c.owned (c.base+word j)
  resumeApart : Clear (Alias p c.owned) c.caller 2

def event (base : Address) (i : Fin 29) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (topic : Machine) : Segment base stop topic [] topic
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final


end Libp2p.StreamPropose.RISCV64
