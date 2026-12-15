import Models.StreamResetRISCV64Contract
import Models.HeapFreeRISCV64Path
import Models.OnStreamResetRISCV64
import Requirements.OnStreamReset
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  input : Address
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


def Call.arg (c : Call) : Region := ⟨c.input,24⟩
def Call.record (c : Call) := OnStreamClose.record c.state c.q.row
def Call.heap (c : Call) : Region := ⟨c.state,c.q.reset.heap.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-16
def Call.localMem (c : Call) : Region := ⟨c.frame-32,48⟩
def Call.slot (c : Call) := c.frame+8
def Call.child (c : Call) : StreamReset.RISCV64.Call :=
  ⟨c.base+352,c.state,c.slot,c.frame,c.base+94,c.q.reset⟩
def Call.owned (c : Call) (a : Address) := c.heap.Contains a ∨ c.localMem.Contains a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.child.text.Contains a ∨ c.child.leaf.text.Contains a ∨
    c.arg.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.slot ∨ c.child.writable a
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧
  (a = c.input+16 ∨ c.writable a ∨ ∃ i, i%8 = 0 ∧ i+8 ≤ c.q.row.extent ∧ a = c.state + word i)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s c.frame c.caller
def staged (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (saved c p s) c.slot (word (OnStreamClose.slot c.q.row))
def result (c : Call) (p : Mapping) (s : Machine) :=
  if selected c.q = 0 then saved c p s else
    reference (storeWord p) (StreamReset.RISCV64.marshal c.child p) c.state c.q
      (StreamReset.RISCV64.spills c.child p (staged c p s))

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  argValid : c.arg.Valid
  inputAligned : c.input.toNat % 8 = 0
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  childValid : c.child.text.Valid
  leafValid : c.child.leaf.text.Valid
  frameValid : c.localMem.Valid
  space : 48 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  image : ImageMapped (p.view s) c.base
  reset : StreamReset.RISCV64.ImageMapped (p.view s) c.child.base
  childEven : c.child.base.toNat % 2 = 0
  childResumeEven : Sail.BitVec.access c.child.caller 0 = 0#1
  childOutside : ∀ site ∈ StreamReset.RISCV64.sites, c.child.base + word site.offset ≠ c.child.caller
  childResume : p.executable c.child.caller
  callee : HeapFree.RISCV64.ImageMapped (p.view s) c.child.leaf.base
  leafEven : c.child.leaf.base.toNat % 2 = 0
  resumeEven : Sail.BitVec.access c.child.leaf.caller 0 = 0#1
  resumeOutside : ∀ site ∈ HeapFree.RISCV64.sites, c.child.leaf.base + word site.offset ≠ c.child.leaf.caller
  resume : p.executable c.child.leaf.caller
  disjoint : ∀ a, c.heap.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.state c.input c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  fetchReset : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.child.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  fetchLeaf : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.child.leaf.text a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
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
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 32) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.OnStreamReset.RISCV64
