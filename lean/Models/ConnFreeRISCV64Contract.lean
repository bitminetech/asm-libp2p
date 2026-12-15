import Models.HeapFreeRISCV64Path
import Models.ConnFreeRISCV64
import Requirements.ConnFree
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.ConnFree.RISCV64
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


def Call.arg (c : Call) : Region := ⟨c.input,8⟩
def Call.heap (c : Call) : Region := ⟨c.state,c.q.heap.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-16
def Call.localMem (c : Call) : Region := ⟨c.frame,16⟩
def Call.slot (c : Call) := c.frame+8
def Call.record (c : Call) := ConnFree.record c.state c.q
def Call.leaf (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-17680,c.state,c.slot,c.frame,c.base+52,c.q.heap⟩
def Call.owned (c : Call) (a : Address) := c.heap.Contains a ∨ c.localMem.Contains a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.leaf.text.Contains a ∨ c.arg.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.slot ∨ ∃ i, HeapFree.Slot c.q.heap i ∧ a = c.state+word i
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧ (a = c.input ∨ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def zero32 (p : Mapping) (s : Machine) (a : Word) := MuxRst.RISCV64.patchU32 s (p.physical a) 0
def spills (c : Call) (p : Mapping) (s : Machine) := storeWord p s c.frame c.caller
def saved (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (debit (storeWord p) c.state c.q
    (clear (storeWord p) (zero32 p) c.state c.q (spills c p s))) c.slot c.q.heap.offset
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (zero32 p) (fun m => storeWord p m c.slot c.q.heap.offset)
    c.state c.q (spills c p s)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  leafValid : c.leaf.text.Valid
  frameValid : c.localMem.Valid
  space : 16 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : ImageMapped (p.view s) c.base
  callee : HeapFree.RISCV64.ImageMapped (p.view s) c.leaf.base
  leafEven : c.leaf.base.toNat % 2 = 0
  resumeEven : Sail.BitVec.access c.leaf.caller 0 = 0#1
  resumeOutside : ∀ site ∈ HeapFree.RISCV64.sites, c.leaf.base + word site.offset ≠ c.leaf.caller
  resume : p.executable c.leaf.caller
  disjoint : ∀ a, c.heap.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.state c.input c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  fetchLeaf : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.leaf.text a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  flag : ∀ t, Stable p s t →
    MuxRst.RISCV64.OrdinaryU32Write t (c.record+4) (p.physical (c.record+4))
  flagContiguous : ∀ i < 4, p.physical (address (c.record+4) i) = address (p.physical (c.record+4)) i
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

def event (base : Address) (i : Fin 16) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.ConnFree.RISCV64
