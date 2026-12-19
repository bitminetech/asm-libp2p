import Requirements.StreamKillRISCV64Equal
import Requirements.PeerOtherRISCV64Equal
import Requirements.GossipPeerUpRISCV64Equal
import Requirements.PeerDownRISCV64Equal
import Requirements.ActionReserveRISCV64Equal
import Requirements.HeapFreeRISCV64Equal
import Models.ConnTeardownRISCV64
import Requirements.ConnTeardown

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
abbrev address (a : Address) (n : Nat) := a + word n

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-240
def Call.kill (c : Call) := c.base-2784
def Call.killRet (c : Call) := c.base+356
def Call.search (c : Call) := c.base-60384
def Call.searchRet (c : Call) := c.base+452
def Call.restart (c : Call) := c.base-40928
def Call.restartRet (c : Call) := c.base+572
def Call.depart (c : Call) := c.base-1760
def Call.departRet (c : Call) := c.base+652
def Call.reserve (c : Call) := c.base-81680
def Call.reserveRet (c : Call) := c.base+720
def Call.release (c : Call) := c.base-82400
def Call.releaseRet (c : Call) := c.base+804
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 8 ≤ j ∧ j < 240 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-2048) 2048
def Call.stackBytes (c : Call) := covers (c.frame-2048) 2288
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.readWord x
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.editWord x

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.access (c : Call) (a : Word) (n : Nat) :=
  n = 8 ∧ c.readable a
def Call.killCall (c : Call) (r : StreamKill.Request) : StreamKill.RISCV64.Call :=
  ⟨c.kill,c.a.state,c.frame+64,c.a.actions,c.frame,c.killRet,r⟩
def Call.upCall (c : Call) : GossipPeerUp.RISCV64.Call :=
  ⟨c.restart,c.a.state,c.frame+64,c.frame,c.restartRet,c.a.q.up⟩
def Call.downCall (c : Call) : PeerDown.RISCV64.Call :=
  ⟨c.depart,c.a.departure (c.frame+64),c.frame,c.departRet⟩
def Call.freeCall (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.release,c.a.state,c.frame+64,c.frame,c.releaseRet,c.a.q.rx⟩

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def view (p : Mapping) (s : Machine) := Arm64.Memory.ofFn (p.view s).byteAt

abbrev volatile := MeshRemove.RISCV64.volatile
structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

  control : BehaviourPenalty.RISCV64.Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)

def Same (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Word, p.ordinary a → ¬c.owned a → t.mem.get? a.toNat = s.mem.get? a.toNat

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  state : s.regs.get? .x10 = some c.a.state
  input : s.regs.get? .x11 = some c.a.input
  actions : s.regs.get? .x12 = some c.a.actions
  now : s.regs.get? .x13 = some c.a.now
  geometry : Geometry c.a
  inputs : Inputs c.a (loadWord p s)
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  space : 2288 ≤ c.stack.toNat
  lower : 82400 ≤ c.base.toNat
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 240 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 852 x ∧ ¬covers c.caller 2 x
  gprs : ScoreInvalid.RISCV64.Initialized s
  flat : ∀ a, p.physical a = a
  mapped : ∀ a : Word, p.ordinary a ↔ (s.mem.get? a.toNat).isSome = true
  data : ∀ a, c.a.data a → p.ordinary a
  stack : ∀ a, c.stackBytes a → p.ordinary a
  text : ∀ a, covers c.base 852 a → p.ordinary a
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ v, (currentlyEnabled .Ext_Zmmul).run t = .ok v t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.access a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.access a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  readAligned : ∀ a n, c.access a n → a.toNat % n = 0
  writeAligned : ∀ a, c.writable a → a.toNat % 8 = 0

def event (base : Address) (i : Fin 213) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.ConnTeardown.RISCV64
