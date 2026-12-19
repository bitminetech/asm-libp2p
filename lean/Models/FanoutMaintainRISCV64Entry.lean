import Models.FanoutMaintainRISCV64
import Models.FanoutListRISCV64Board
import Requirements.CandidatesRISCV64Equal
import Requirements.ShuffleRISCV64Equal
import Requirements.FanoutMaintain

noncomputable section
namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (ScalarBoard SystemRegistersAgree IsSystemRegister)
open VarintLength.RISCV64 (patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement
abbrev address (a : Address) (n : Nat) := a + word n

abbrev Relocation := Shuffle.RISCV64.Relocation

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word
  d : Relocation
  r : Relocation
  f : Relocation
  cpu : Machine → CPU

def Call.frame (c : Call) := c.stack-96
def Call.rangePtr (c : Call) := c.frame+64
def Call.candidates (c : Call) := c.base-5504
def Call.shuffle (c : Call) := c.base-51216
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+88
def Call.nested (c : Call) := covers (c.frame-656) 656
def Call.stackBytes (c : Call) := covers (c.frame-656) 752
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.control x ∨ x = c.a.topic+296 ∨ x = c.a.topic+304 ∨
  x = c.a.topic+8 ∨ x = c.a.topic+312 ∨ x = c.a.topic+288 ∨
  (∃ j, j < c.a.q.count ∧ x = c.a.flags j)
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.edit x

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.access (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ c.readable a) ∨ (n = 4 ∧ ∃ i, i < c.a.q.count ∧ a = c.a.item i)
def Call.scan (c : Call) (k : Word) (q : Candidates.Request) : Candidates.RISCV64.Call :=
  ⟨c.candidates,c.a.list,c.a.transfer,c.a.peers,c.a.column,c.frame,k,q⟩

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def loadPeer (p : Mapping) (s : Machine) (a : Word) : Index := mappedBytes (p.view s) a 4
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def view (p : Mapping) (s : Machine) := Arm64.Memory.ofFn (p.view s).byteAt

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16
  | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

/-- The physical mapping is the SHA scalar board's flat RAM. The current Sail
    state remains the execution state across both kinds of calls. -/
structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  initialized : ∀ r, r ≠ .PC → r ≠ .nextPC → (s.regs.get? r).isSome → (t.regs.get? r).isSome
  mapped : ∀ a : Word, p.ordinary a → (t.mem.get? a.toNat).isSome = true

def Same (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Word, p.ordinary a → ¬c.owned a → t.mem.get? a.toNat = s.mem.get? a.toNat

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  peers : s.regs.get? .x10 = some c.a.peers
  column : s.regs.get? .x11 = some c.a.column
  transfer : s.regs.get? .x12 = some c.a.transfer
  list : s.regs.get? .x13 = some c.a.list
  topic : s.regs.get? .x14 = some c.a.topic
  drbg : s.regs.get? .x15 = some c.a.drbg
  geometry : Geometry c.a
  inputs : Inputs c.a (loadWord p s) (loadPeer p s) (p.view s).byteAt
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  space : 752 ≤ c.stack.toNat
  lower : 51216 ≤ c.base.toNat
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 96 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 416 x ∧ ¬covers c.caller 2 x
  board : ScalarBoard s
  flat : ∀ a, p.physical a = a
  mapped : ∀ a : Word, p.ordinary a ↔ (s.mem.get? a.toNat).isSome = true
  data : ∀ a, c.a.data a → p.ordinary a
  stack : ∀ a, c.stackBytes a → p.ordinary a
  text : ∀ a, covers c.base 416 a → p.ordinary a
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
    t.regs.get? .cur_privilege = some .Machine ∧ (translationMode .Machine).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    Candidates.RISCV64.OnBoard.OrdinaryWordWrite t a (p.physical a)
  readAligned : ∀ a n, c.access a n → a.toNat % n = 0
  writeAligned : ∀ a, c.writable a → a.toNat % 8 = 0
  scanEnvironment : ∀ (t : Machine) (q : Candidates.Request) (k : Word),
    Stable p s t → Same c p s t → t.regs.get? .PC = some c.candidates →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x1 = some k →
    (k = c.base+268 ∨ k = c.base+112) →
    t.regs.get? .x10 = some c.a.peers → t.regs.get? .x11 = some c.a.column →
    t.regs.get? .x12 = some c.a.transfer → t.regs.get? .x13 = some c.a.list →
    (q = initial c.a.q ∨ q = intake c.a.q) → Candidates.Valid q →
    Candidates.Inputs (loadWord p t) (loadPeer p t) c.a.peers c.a.column q →
    Candidates.Transfer (loadWord p t) c.a.transfer q →
    Candidates.RISCV64.OnBoard.Boundary (c.scan k q) p t
  drawEnvironment : ∀ t : Machine, Stable p s t → Same c p s t →
    t.regs.get? .PC = some c.shuffle → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x1 = some (c.base+300) → t.regs.get? .x10 = some c.a.list →
    t.regs.get? .x11 = some c.rangePtr → t.regs.get? .x12 = some c.a.drbg →
    loadWord p t c.rangePtr = 0 → loadWord p t (c.rangePtr+8) = word (pool c.a.q).length →
    Shuffle.RISCV64.Entry c.shuffle c.d c.r c.f (c.cpu t) t ∧
    (∀ a, p.ordinary a → (c.cpu t).mem.canRead a 1 = true) ∧
    (∀ x, (Shuffle.RISCV64.buffers c.shuffle c.d c.r c.f (c.cpu t)).Scratch x → c.nested x)

def event (base : Address) (i : Fin 104) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.FanoutMaintain.RISCV64
