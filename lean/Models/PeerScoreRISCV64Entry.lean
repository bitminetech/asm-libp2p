import Models.PeerScoreRISCV64Execution
import Requirements.PeerScore
import Requirements.PeerIdxRISCV64Equal
import Requirements.ParamsRISCV64Equal
import Requirements.PeerTopicAtRISCV64Equal
import Requirements.IpCountRISCV64Equal
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.PeerScore.RISCV64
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

def Call.frame (c : Call) := c.stack-176
def Call.peerIndex (c : Call) := c.base-20768
def Call.params (c : Call) := c.base-464
def Call.cell (c : Call) := c.base-20640
def Call.count (c : Call) := c.base+672
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, j < 176 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.stackBytes (c : Call) := covers c.frame 176
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ covers c.a.output 8 x
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ x = c.a.output
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.access (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ c.localWord a) ∨ c.a.readable a n
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def loadPhase (p : Mapping) (s : Machine) (a : Word) : BitVec 32 := mappedBytes (p.view s) a 4

/-- Includes temporary changes to the saved registers inside the frame. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x11 | .x12 | .x13
  | .x14 | .x15 | .x16 | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25
  | .x26 | .x27 | .x28 | .x29 | .x30 | .x31 | .f0 | .f1 | .f10 | .f11 | .f12 | .f17 => true
  | _ => false

inductive Control : Option (BitVec 32) → Option Word → Option (BitVec 32) → Option Word → Prop where
  | same (f m) : Control f m f m
  | dirty {f m c status} (prior : Control f m c (some status)) :
      Control f m c (some (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1))
  | sticky {f m c status} (prior : Control f m (some c) status) (ff : BitVec 5) :
      Control f m (some (Sail.BitVec.updateSubrange c 4 0 (_get_Fcsr_FFLAGS c ||| ff))) status

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

  control : Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)

def Same (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Word, p.ordinary a → ¬c.owned a → t.mem.get? a.toNat = s.mem.get? a.toNat

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  state : s.regs.get? .x10 = some c.a.state
  peer : s.regs.get? .x11 = some c.a.peer
  now : s.regs.get? .x12 = some c.a.now
  output : s.regs.get? .x13 = some c.a.output
  geometry : Geometry c.a
  inputs : Inputs c.a (loadWord p s) (loadPhase p s)
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  space : 176 ≤ c.stack.toNat
  lower : 20768 ≤ c.base.toNat
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 664 x ∧ ¬covers c.caller 2 x
  saved : ∀ r, r ∈ [Register.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] →
    ∃ v, s.regs.get? r = some v
  rounding : ∃ c, s.regs.get? .fcsr = some c ∧ _get_Fcsr_FRM c = 0
  flat : ∀ a, p.physical a = a
  mapped : ∀ a : Word, p.ordinary a ↔ (s.mem.get? a.toNat).isSome = true
  data : ∀ a, c.a.data a → p.ordinary a
  stack : ∀ a, c.stackBytes a → p.ordinary a
  text : ∀ a, covers c.base 664 a → p.ordinary a
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_D).run t = .ok true t ∧ (currentlyEnabled .Ext_Zdinx).run t = .ok false t ∧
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

def event (base : Address) (i : Fin 166) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → Binary64.File → List Observation → Machine → Binary64.File → Prop
  | done (state : Machine) (file : Binary64.File) : Segment base stop state file [] state file
  | next {before after final : Machine} {input output result : Binary64.File}
      {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr input).run before = .ok (true,output) after)
      (rest : Segment base stop after output tail final result) :
      Segment base stop before input (observe base site before :: tail) final result

end Libp2p.PeerScore.RISCV64
