import Requirements.PruneToRISCV64Equal
import Requirements.GSAnnounceRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Models.OnUnsubscribeRISCV64
import Requirements.OnUnsubscribe

noncomputable section
namespace Libp2p.OnUnsubscribe.RISCV64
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

def Call.frame (c : Call) := c.stack-128
def Call.prune (c : Call) := c.base-24112
def Call.pruneRet (c : Call) := c.base+264
def Call.remove (c : Call) := c.base-21904
def Call.removeRet (c : Call) := c.base+332
def Call.announce (c : Call) := c.base-27104
def Call.announceRet (c : Call) := c.base+388
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4224
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.input+16 ∨ x = c.a.state+1352 ∨ x = c.a.state+1344 ∨
  (∃ i, i < c.a.q.count ∧ (x = c.a.topic i ∨ x = c.a.topic i+16 ∨ x = c.a.topic i+8 ∨
    x = c.a.topic i+312 ∨ x = c.a.topic i+288 ∨ x = c.a.topic i+296)) ∨
  (∃ i, active c.a.q i ∧ ∃ j, j < c.a.q.peers ∧ x = c.a.cell i j) ∨
  x = c.a.state+1328 ∨ x = c.a.state+1336 ∨ x = c.a.state+1360 ∨ x = c.a.now ∨ x = c.a.state+840
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.name.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.topic i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ i, active c.a.q i ∧ (x = c.a.topic i+8 ∨ x = c.a.topic i)

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.access (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ c.readable a) ∨ (n = 1 ∧ c.byteRead a)
def Call.pruneCall (c : Call) (j : Nat) : PruneTo.RISCV64.Call :=
  ⟨c.prune,c.a.state,c.frame+80,c.frame,c.pruneRet,(c.a.q.row j).prune⟩
def Call.leave (c : Call) (i j : Nat) : MeshRemove.RISCV64.Call :=
  ⟨c.remove,c.a.cell i j,c.a.topic i,c.frame+96,c.a.state+920,c.frame,c.removeRet,(c.a.q.row j).leave⟩
def Call.broadcast (c : Call) : GSAnnounce.RISCV64.Call :=
  ⟨c.announce,c.a.state,c.frame+56,c.frame,c.announceRet,c.a.q.announce⟩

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
  input : s.regs.get? .x10 = some c.a.input
  state : s.regs.get? .x11 = some c.a.state
  now : s.regs.get? .x12 = some c.a.now
  geometry : Geometry c.a
  inputs : Inputs c.a (loadWord p s) (p.view s).byteAt
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  space : 4224 ≤ c.stack.toNat
  lower : 27104 ≤ c.base.toNat
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 128 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 444 x ∧ ¬covers c.caller 2 x
  gprs : ScoreInvalid.RISCV64.Initialized s
  flat : ∀ a, p.physical a = a
  mapped : ∀ a : Word, p.ordinary a ↔ (s.mem.get? a.toNat).isSome = true
  data : ∀ a, c.a.data a → p.ordinary a
  stack : ∀ a, c.stackBytes a → p.ordinary a
  text : ∀ a, covers c.base 444 a → p.ordinary a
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

def event (base : Address) (i : Fin 111) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.OnUnsubscribe.RISCV64
