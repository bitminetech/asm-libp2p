import Models.PeerEvictRISCV64
import Requirements.PeerReleaseRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
def leaf (b : Address) := b + 176#64

structure Call where
  base : Address
  shape : Address
  rows : Address
  peers : Address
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

def Call.frameBase (c : Call) : Address := c.stack - 16
def Call.wholeFrame (c : Call) : Region := ⟨c.stack - 16, 16⟩
abbrev Call.arg (c : Call) : Region := ⟨c.shape,16⟩
def Call.record (c : Call) (i : Nat) : Region := ⟨peer c.peers i,184⟩
def Call.row (c : Call) (i : Nat) : Region := ⟨topicRow c.rows c.q i,c.q.row.span⟩
def Call.owned (c : Call) (i : Nat) :=
  PeerRelease.RISCV64.Owned c.q.row (topicRow c.rows c.q i) (peer c.peers i)
abbrev Call.out (c : Call) : Region := ⟨c.output, 8⟩
abbrev Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨leaf c.base, PeerRelease.RISCV64.executableExtent⟩
def Call.frameWord (c : Call) (a : Address) := a = c.frameBase

inductive Call.readable (c : Call) : Address → Nat → Prop
  | frame : readable c c.frameBase 8
  | shape : readable c c.shape 8
  | count : readable c (c.shape+8) 8
  | state (i : Nat) (hi : i < c.q.count) : readable c (peer c.peers i+4) 4
  | expires (i : Nat) (hi : i < c.q.count) : readable c (peer c.peers i+152) 8

structure Boundary (c : Call) (p : Discv5.RISCV64.LinuxRAM.Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  shapePtr : s.regs.get? .x10 = some c.shape
  rowsPtr : s.regs.get? .x11 = some c.rows
  peersPtr : s.regs.get? .x12 = some c.peers
  outputPtr : s.regs.get? .x13 = some c.output
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  leafValid : c.leafText.Valid
  upper : c.base.toNat + 176 + PeerRelease.RISCV64.executableExtent ≤ 2^64
  frameValid : c.wholeFrame.Valid
  space : 16 ≤ c.stack.toNat
  peersExtent : c.peers.toNat + c.q.count * 184 ≤ 2^64
  rowsExtent : c.rows.toNat + c.q.count * c.q.row.span ≤ 2^64
  recordValid : ∀ i < c.q.count, (c.record i).Valid
  rowValid : ∀ i < c.q.count, (c.row i).Valid
  argValid : c.arg.Valid
  outValid : c.out.Valid
  image : ImageMapped (p.view s) c.base
  leafImage : PeerRelease.RISCV64.ImageMapped (p.view s) (leaf c.base)
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  outsideLeaf : ∀ site ∈ PeerRelease.RISCV64.sites, leaf c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  shapeAligned : c.shape.toNat % 8 = 0
  recordAligned : ∀ i < c.q.count, (peer c.peers i).toNat % 8 = 0
  rowAligned : ∀ i < c.q.count, (topicRow c.rows c.q i).toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  fields : Fields (fun a => mappedBytes (p.view s) a 8) c.shape c.q
  table : Table (fun a => mappedBytes (p.view s) a 4) (fun a => mappedBytes (p.view s) a 8) c.peers c.q
  multiplyProfile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ enabled,
      (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.leafText a n) →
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
  frameRecord : ∀ i < c.q.count, physicalApart p c.wholeFrame (c.record i)
  frameInput : physicalApart p c.wholeFrame c.arg
  frameOutput : physicalApart p c.wholeFrame c.out
  frameText : physicalApart p c.wholeFrame c.text
  frameLeaf : physicalApart p c.wholeFrame c.leafText
  outputInput : physicalApart p c.out c.arg
  outputText : physicalApart p c.out c.text
  outputLeaf : physicalApart p c.out c.leafText
  outputReturn : ∀ a, c.out.Contains a → ∀ i < 2,
    p.physical (c.caller + BitVec.ofNat 64 i) ≠ p.physical a
  frameReturn : ∀ a, c.wholeFrame.Contains a → ∀ i < 2,
    p.physical (c.caller + BitVec.ofNat 64 i) ≠ p.physical a
  distinct : ∀ i < 8, ∀ j < 8,
    p.physical (c.output + BitVec.ofNat 64 i) = p.physical (c.output + BitVec.ofNat 64 j) → i = j

  stateWrite : ∀ i < c.q.count, ∀ t, Stable p s t →
    let a := peer c.peers i + 4
    MuxRst.RISCV64.OrdinaryU32Write t a (p.physical a)
  stateContiguous : ∀ i < c.q.count, ∀ j < 4, let a := peer c.peers i + 4
    p.physical (a + BitVec.ofNat 64 j) = p.physical a + BitVec.ofNat 64 j
  wordWrite : ∀ i < c.q.count, ∀ j < c.q.row.count, ∀ t, Stable p s t →
    let a := PeerRelease.cell (topicRow c.rows c.q i) j
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  wordContiguous : ∀ i < c.q.count, ∀ j < c.q.row.count, ∀ k < 8,
    let a := PeerRelease.cell (topicRow c.rows c.q i) j
    p.physical (a + BitVec.ofNat 64 k) = p.physical a + BitVec.ofNat 64 k
  slotOrdinary : ∀ i < c.q.count, ∀ a, c.owned i a → p.ordinary (p.physical a)
  slotDistinct : ∀ i < c.q.count, ∀ j < c.q.count, ∀ a b, c.owned i a → c.owned j b →
    p.physical a = p.physical b → a = b
  slotSeparate : ∀ i < c.q.count, ∀ j < c.q.count, ∀ x < 184, ∀ y < c.q.row.span,
    p.physical (peer c.peers i + BitVec.ofNat 64 x) ≠ p.physical (topicRow c.rows c.q j + BitVec.ofNat 64 y)
  slotApart : ∀ i < c.q.count, ∀ a, c.owned i a → ∀ b,
    c.wholeFrame.Contains b ∨ c.out.Contains b ∨ c.arg.Contains b ∨ c.text.Contains b ∨ c.leafText.Contains b →
    p.physical b ≠ p.physical a
  slotReturn : ∀ i < c.q.count, ∀ a, c.owned i a → ∀ j < 2,
    p.physical (c.caller + BitVec.ofNat 64 j) ≠ p.physical a

def event (base : Address) (i : Fin 32) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def initial (c : Call) : List Observation :=
  [event c.base 0,event c.base 1 (some (c.frameBase,8)),event c.base 2 (some (c.shape+8,8)),
   event c.base 3,event c.base 4,event c.base 5,event c.base 6]

def visit (c : Call) (i : Nat) : List Observation :=
  [event c.base 7,event c.base 8,event c.base 9,event c.base 10,
   event c.base 11 (some (peer c.peers i+4,4)),event c.base 12] ++
  if retained c.q i then
    [event c.base 13 (some (peer c.peers i+152,8)),event c.base 14] ++
      if (c.q.entry i).expires ≤ expiry c.q (winner c.q (i+1)) then
        [event c.base 15,event c.base 16,event c.base 17] else []
  else []

def scan (c : Call) : Nat → List Observation
  | 0 => []
  | i+1 => visit c i ++ scan c i

def dispatch (c : Call) : List Observation :=
  [event c.base 7,event c.base 18 (some (c.output,8)),event c.base 19] ++
    if selected c.q = none then [] else
    [event c.base 20,event c.base 21,event c.base 22,event c.base 23 (some (c.shape,8)),
     event c.base 24,event c.base 25,event c.base 26,event c.base 27]

def before (c : Call) := initial c ++ scan c c.q.count ++ dispatch c
def afterCall (c : Call) := [event c.base 28,event c.base 29 (some (c.frameBase,8)),
  event c.base 30,event c.base 31]
def inner (c : Call) :=
  ((selected c.q).map fun i => PeerRelease.RISCV64.publicTrace (leaf c.base) c.shape
    (topicRow c.rows c.q i) (peer c.peers i) c.q.row).getD []
def events (c : Call) := before c ++ inner c ++ afterCall c

def spills (c : Call) (p : Mapping) (s : Machine) := patchWord s (p.physical c.frameBase) c.caller
def marked (c : Call) (p : Mapping) (s : Machine) :=
  patchWord (spills c p s) (p.physical c.output) (result c.q)
def expected (c : Call) (p : Mapping) (s : Machine) :=
  reference (PeerRelease.RISCV64.setState p) (PeerRelease.RISCV64.store p) c.rows c.peers c.q (marked c p s)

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

def Invoke (c : Call) (p : Mapping) (u v : Machine) : Prop :=
  (selected c.q = none ∧ v = u) ∨
  ∃ i, selected c.q = some i ∧
    PeerRelease.RISCV64.Boundary p u (leaf c.base) c.shape (topicRow c.rows c.q i)
      (peer c.peers i) (c.base+112) c.q.row ∧
    PeerRelease.RISCV64.FirstReturn (leaf c.base) (c.base+112) u (inner c) v

def Run (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∃ u v, Segment c.base c.caller s (before c) u ∧ Invoke c p u v ∧
    v.regs.get? .PC = some (c.base+112) ∧ Segment c.base c.caller v (afterCall c) t

end Libp2p.PeerEvict.RISCV64
