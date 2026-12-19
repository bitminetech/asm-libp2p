import Requirements.PbNextRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Models.CtlPruneRISCV64
import Requirements.CtlPrune

noncomputable section
namespace Libp2p.CtlPrune.RISCV64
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
def Call.io (c : Call) := c.frame+80
def Call.decoder (c : Call) := c.base-38448
def Call.remove (c : Call) := c.base-53920
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120
def Call.nested (c : Call) := covers (c.frame-80) 80
def Call.stackBytes (c : Call) := covers (c.frame-80) 208
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.request ∨ x = c.a.request+8 ∨ x = c.a.request+16 ∨
  x = c.a.request+24 ∨ x = c.a.request+32 ∨
  (∃ j, j < c.a.q.count ∧ (x = c.a.topic j ∨ x = c.a.topic j+16 ∨ x = c.a.cell j ∨ x = c.a.cell j+16))
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.input.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.row i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ j, target c.a.q = some j ∧ x = c.a.cell j+16

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.access (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ c.readable a) ∨ (n = 1 ∧ c.byteRead a)
def Call.scan (c : Call) (n : Nat) : PbNext.RISCV64.Call :=
  ⟨c.decoder,c.a.chunk n,c.io,c.frame,c.base+92,next c.a.q n⟩
def Call.leave (c : Call) (i : Nat) : MeshRemove.RISCV64.Call :=
  ⟨c.remove,c.a.cell i,c.a.topic i,c.a.request+32,c.a.request+40,c.frame,c.base+364,(c.a.q.row i).mesh⟩

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def view (p : Mapping) (s : Machine) := Arm64.Memory.ofFn (p.view s).byteAt

abbrev volatile := MeshRemove.RISCV64.volatile
abbrev Stable := MeshRemove.RISCV64.Stable

def Same (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Word, p.ordinary a → ¬c.owned a → t.mem.get? a.toNat = s.mem.get? a.toNat

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  input : s.regs.get? .x10 = some (c.a.input)
  request : s.regs.get? .x11 = some (c.a.request)
  topics : s.regs.get? .x12 = some (c.a.topics)
  cells : s.regs.get? .x13 = some (c.a.cells)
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
  space : 208 ≤ c.stack.toNat
  lower : 53920 ≤ c.base.toNat
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 128 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 412 x ∧ ¬covers c.caller 2 x
  gprs : ScoreInvalid.RISCV64.Initialized s
  flat : ∀ a, p.physical a = a
  mapped : ∀ a : Word, p.ordinary a ↔ (s.mem.get? a.toNat).isSome = true
  data : ∀ a, c.a.data a → p.ordinary a
  stack : ∀ a, c.stackBytes a → p.ordinary a
  text : ∀ a, covers c.base 412 a → p.ordinary a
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
  scanEnvironment : ∀ n, n ≤ c.a.q.input.length → ∀ t : Machine, Stable p s t → Same c p s t →
    t.regs.get? .PC = some c.decoder → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x1 = some (c.base+92) →
    t.regs.get? .x10 = some (c.a.chunk n) → t.regs.get? .x11 = some (c.io) →
    PbNext.Valid (next c.a.q n) →
    PbNext.Inputs (p.view t).byteAt (loadWord p t) (c.a.chunk n) c.io (next c.a.q n) →
    PbNext.RISCV64.Boundary (c.scan n) p t
  removeEnvironment : ∀ i, target c.a.q = some i → ∀ t : Machine, Stable p s t → Same c p s t →
    t.regs.get? .PC = some c.remove → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x1 = some (c.base+364) →
    t.regs.get? .x10 = some (c.a.cell i) → t.regs.get? .x11 = some (c.a.topic i) →
    t.regs.get? .x12 = some (c.a.request+32) → t.regs.get? .x13 = some (c.a.request+40) →
    MeshRemove.valid (c.a.q.row i).mesh →
    MeshRemove.Inputs (loadWord p t) (c.a.cell i) (c.a.topic i) (c.a.request+32) (c.a.request+40) (c.a.q.row i).mesh →
    MeshRemove.RISCV64.Boundary (c.leave i) p t

def event (base : Address) (i : Fin 103) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.CtlPrune.RISCV64
