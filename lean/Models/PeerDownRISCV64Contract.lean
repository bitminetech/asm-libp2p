import Requirements.PeerDown
import Requirements.GossipPeerDownRISCV64Equal
import Requirements.ActionReserveRISCV64Equal
import Requirements.PeerReleaseRISCV64Equal
import Requirements.CopyRISCV64Equal
import Models.PeerDownRISCV64
import Requirements.ScoreInvalidRISCV64Equal

noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  a : Args
  stack : Address
  caller : Address

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

  control : BehaviourPenalty.RISCV64.Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)

abbrev Trace := ScoreInvalid.RISCV64.Trace
abbrev Controls := Option (BitVec 32) × Option (BitVec 64)
def controls (s : Machine) : Controls := (s.regs.get? .fcsr, s.regs.get? .mstatus)
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-96
def Call.work (c : Call) := c.frame
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+88
def Call.localMem (c : Call) : Region := ⟨c.frame,96⟩
def Call.nested (c : Call) : Region := ⟨c.frame-144,144⟩
def Call.stackBytes (c : Call) (a : Address) := c.localMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.stackBytes a ∨ c.a.changes a
def Call.writable (c : Call) (a : Address) := c.localWord a ∨ c.a.mutable a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.localWord a ∨ c.a.dataWord a ∨ c.a.input a)
def Call.gossip (c : Call) : GossipPeerDown.RISCV64.Call :=
  ⟨c.base-38896,c.a.child,c.frame,c.base+36⟩
def Call.protected (c : Call) (x : Address) :=
  c.text.Contains x ∨ covers c.a.request 48 x ∨ covers c.caller 2 x ∨
    c.gossip.protected x ∨ covers (c.base-79920) ShellEvent.RISCV64.executableExtent x ∨
    covers (c.base-81344) Copy.RISCV64.executableExtent x ∨
    covers (c.base-57904) PeerRelease.RISCV64.executableExtent x

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def Call.buffers (c : Call) : List Region :=
  [⟨c.work,48⟩,⟨c.a.source,48⟩,⟨c.a.target,48⟩]

def Unchanged (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ x : Word, (∀ a, c.owned a → x ≠ p.physical a) → t.mem[x.toNat]? = s.mem[x.toNat]?

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.a.state
  requestPtr : s.regs.get? .x11 = some c.a.request
  actionsPtr : s.regs.get? .x12 = some c.a.actions
  identity : Identity c.a (p.view s).byteAt
  geometry : Geometry c.a
  inputs : Inputs c.a (loadWord p s)
  gprs : ScoreInvalid.RISCV64.Initialized s
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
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

  floatProfile : ∀ t, Stable p s t → BehaviourPenalty.RISCV64.Profile t
  frameValid : c.localMem.Valid
  space : 240 ≤ c.stack.toNat
  extent : c.base.toNat + 300 ≤ 2^64
  lower : 81344 ≤ c.base.toNat
  independent : ∀ a, c.stackBytes a → ¬covers c.a.state c.a.q.departure.extent a ∧ ¬covers c.a.request 48 a ∧ ¬c.a.actionBytes a
  inFrame : ∀ a, c.localWord a → ∀ j < 8, c.localMem.Contains (address a j)
  aligned : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  isolated : ∀ a, c.writable a → ∀ b, c.readable b 8 → a ≠ b →
    ∀ i < 8, ∀ j < 8, p.physical (address b j) ≠ address (p.physical a) i
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

  noAlias : ∀ x, c.owned x → ∀ a, c.readable a 8 → ∀ j < 8, address a j ≠ x →
    p.physical (address a j) ≠ p.physical x
  sourceApart : ∀ x, c.owned x → ∀ i < c.a.q.id.length,
    p.physical (c.a.source + word i) ≠ p.physical x
  frameAlign : c.frame.toNat % 16 = 0
  gossipEnvironment : ∀ t, Stable p s t → ScoreInvalid.RISCV64.Initialized t → Unchanged c p s t →
    t.regs.get? .PC = some (c.base-38896) → t.regs.get? .x1 = some (c.base+36) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.a.state → t.regs.get? .x11 = some c.a.request →
    GossipPeerDown.Geometry c.a.child → GossipPeerDown.Inputs c.a.child (loadWord p t) →
    GossipPeerDown.RISCV64.Boundary c.gossip p t
  actionEnvironment : ∀ t, Stable p s t → Unchanged c p s t →
    t.regs.get? .PC = some (c.base-79920) → t.regs.get? .x1 = some (c.base+64) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.a.actions → t.regs.get? .x11 = some c.work →
    ShellEvent.Valid c.a.q.action → ListHeader c.a (loadWord p t) →
    loadWord p t c.work = 80 → loadWord p t (c.work+8) = 8 →
    ShellEvent.RISCV64.Boundary p t (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action
  copyEnvironment : ∀ t, Stable p s t → Unchanged c p s t →
    t.regs.get? .PC = some (c.base-81344) → t.regs.get? .x1 = some (c.base+164) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.work → t.regs.get? .x11 = some c.a.source → t.regs.get? .x12 = some c.a.target →
    ShellEvent.Fits c.a.q.action → Descriptor c.a (loadWord p t) c.work → c.a.q.id.length ≤ 48 →
    Copy.RISCV64.Entry p (c.base-81344) c.work c.a.source c.a.target (c.base+164) c.buffers t
  releaseEnvironment : ∀ t, Stable p s t → Unchanged c p s t →
    t.regs.get? .PC = some (c.base-57904) → t.regs.get? .x1 = some (c.base+284) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.work → t.regs.get? .x11 = some c.a.child.cell → t.regs.get? .x12 = some c.a.peer →
    PeerRelease.Valid c.a.q.release → loadWord p t c.work = word c.a.q.release.count →
    PeerRelease.RISCV64.Boundary p t (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release

def event (base : Address) (i : Fin 75) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.PeerDown.RISCV64
