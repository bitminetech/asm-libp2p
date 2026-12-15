import Models.SeenFindRISCV64
import Requirements.IdxFindRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open IdxFind (Request DataAt SameLayout)
open IdxFind.RISCV64 (Borrowed OutByte)
open VarintLength.RISCV64 (patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
def leaf (b : Address) := b - 112#64

structure Call where
  base : Address
  node : Address
  input : Address
  output : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.frameBase (c : Call) : Address := c.stack - 32
def Call.wholeFrame (c : Call) : Region := ⟨c.stack - 32, 32⟩
abbrev Call.state (c : Call) : Region := ⟨c.node, c.q.extent⟩
abbrev Call.arg (c : Call) : Region := ⟨c.input, 80⟩
abbrev Call.out (c : Call) : Region := ⟨c.output, 8⟩
abbrev Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.idxText (c : Call) : Region := ⟨leaf c.base, IdxFind.RISCV64.executableExtent⟩
def Call.slot (c : Call) (off : Nat) := c.frameBase + BitVec.ofNat 64 off
def Call.frameWord (c : Call) (a : Address) : Prop := ∃ i : Fin 3, a = c.slot (i.val * 8)
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  Borrowed c.q c.node c.input a n ∨ ((c.frameWord a ∨ a = c.output) ∧ n = 8)

structure Boundary (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.node
  inputPtr : s.regs.get? .x11 = some c.input
  outputPtr : s.regs.get? .x12 = some c.output
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid .seen c.q
  textValid : c.text.Valid
  idxValid : c.idxText.Valid
  lower : 112 ≤ c.base.toNat
  frameValid : c.wholeFrame.Valid
  space : 32 ≤ c.stack.toNat
  stateValid : c.state.Valid
  argValid : c.arg.Valid
  outValid : c.out.Valid
  image : ImageMapped (p.view s) c.base
  idxImage : IdxFind.RISCV64.ImageMapped (p.view s) (leaf c.base)
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  outsideLeaf : ∀ site ∈ IdxFind.RISCV64.sites, leaf c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.node.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  data : DataAt (fun a => mappedBytes (p.view s) a 8)
    (fun a => mappedBytes (p.view s) a 4) (p.view s).byteAt c.node c.input c.q
  multiplyProfile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ enabled,
      (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.idxText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.frameWord a ∨ a = c.output →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.frameWord a ∨ a = c.output → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.frameWord a ∨ a = c.output → ∀ i < 8,
    p.ordinary (p.physical a + BitVec.ofNat 64 i)
  frameInjective : ∀ a b, c.wholeFrame.Contains a → c.wholeFrame.Contains b →
    a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.wholeFrame c.state
  frameInput : physicalApart p c.wholeFrame c.arg
  frameOutput : physicalApart p c.wholeFrame c.out
  frameText : physicalApart p c.wholeFrame c.text
  frameIdx : physicalApart p c.wholeFrame c.idxText
  outputState : physicalApart p c.out c.state
  outputInput : physicalApart p c.out c.arg
  outputText : physicalApart p c.out c.text
  outputIdx : physicalApart p c.out c.idxText
  outputReturn : ∀ a, OutByte c.output a → ∀ i < 2,
    p.physical (c.caller + BitVec.ofNat 64 i) ≠ p.physical a
  frameReturn : ∀ a, c.wholeFrame.Contains a → ∀ i < 2,
    p.physical (c.caller + BitVec.ofNat 64 i) ≠ p.physical a
  distinct : ∀ i < 8, ∀ j < 8,
    p.physical (c.output + BitVec.ofNat 64 i) = p.physical (c.output + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 19) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def before (c : Call) : List Observation :=
  [event c.base 0,event c.base 1 (some (c.slot 0,8)),event c.base 2 (some (c.slot 8,8)),
   event c.base 3 (some (c.slot 16,8)),event c.base 4]

def afterCall (c : Call) : List Observation :=
  [event c.base 5 (some (c.slot 8,8)),event c.base 6 (some (c.slot 16,8)),
   event c.base 7 (some (c.output,8)),event c.base 8 (some (c.input+24,8)),
   event c.base 9,event c.base 10 (some (c.input+16,8)),event c.base 11,event c.base 12,
   event c.base 13,event c.base 14,event c.base 15 (some (c.output,8)),
   event c.base 16 (some (c.slot 0,8)),event c.base 17,event c.base 18]

def inner (c : Call) := IdxFind.RISCV64.publicTrace (leaf c.base) c.node c.input c.output c.q
def events (c : Call) := before c ++ inner c ++ afterCall c

def spills (c : Call) (p : Mapping) (s : Machine) :=
  let f := patchWord s (p.physical (c.slot 0)) c.caller
  let g := patchWord f (p.physical (c.slot 8)) c.input
  patchWord g (p.physical (c.slot 16)) c.output

def expected (c : Call) (p : Mapping) (s : Machine) :=
  let t := patchWord (spills c p s) (p.physical c.output) (IdxFind.reference c.q)
  patchWord t (p.physical c.output) (reference c.q)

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

def Run (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∃ u v, Segment c.base c.caller s (before c) u ∧
    IdxFind.RISCV64.Boundary p u (leaf c.base) c.node c.input c.output (c.base+12) c.q ∧
    IdxFind.RISCV64.FirstReturn (leaf c.base) (c.base+12) u (inner c) v ∧
    v.regs.get? .PC = some (c.base+12) ∧ Segment c.base c.caller v (afterCall c) t

end Libp2p.SeenFind.RISCV64
