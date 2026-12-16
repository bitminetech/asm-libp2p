import Requirements.MsPutRISCV64Equal
import Models.HeapFreeRISCV64Path
import Models.ChunkTakeRISCV64
import Requirements.ChunkTake
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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
  output : Address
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
def Call.slot (c : Call) := c.input+8
def Call.receipt (c : Call) : Region := ⟨c.slot,8⟩
def Call.src (c : Call) := source c.state c.q
def Call.dst (c : Call) := dest c.output c.q
def Call.payload (c : Call) (a : Address) := ∃ i < (count c.q).toNat, a = address c.dst i
def Call.borrowed (c : Call) (a : Address) := ∃ i < (count c.q).toNat, a = address c.src i
def Call.extra (c : Call) (a : Address) := a = c.input+16 ∨ a = c.input+24
def Call.leaf (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-30688,c.state,c.input,c.frame,c.base+156,c.q.heap⟩
def Call.owned (c : Call) (a : Address) := c.heap.Contains a ∨ c.localMem.Contains a ∨ c.receipt.Contains a ∨ c.payload a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.leaf.text.Contains a ∨ c.arg.Contains a ∨ (∃ i < 2, a = address c.caller i) ∨
  ∃ x, c.extra x ∧ ∃ i < 8, a = address x i

def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.slot ∨ ∃ i, HeapFree.Slot c.q.heap i ∧ a = c.state+word i
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧ (a = c.input ∨ c.writable a ∨ c.extra a)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ n = 1 ∧ (c.borrowed a ∨ c.payload a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) := storeWord p s c.frame c.caller
def copied (c : Call) (p : Mapping) (s : Machine) :=
  copy (p.view s).byteAt (MsPut.RISCV64.writeByte p) c.src c.dst (spills c p s) (count c.q).toNat
def updated (c : Call) (p : Mapping) (s : Machine) :=
  advance (storeWord p) c.state c.input c.q (copied c p s)
def saved (c : Call) (p : Mapping) (s : Machine) :=
  detach (storeWord p) c.state c.q (updated c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (p.view s).byteAt (MsPut.RISCV64.writeByte p) (storeWord p) id
    c.state c.input c.output c.q (spills c p s)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  destPtr : s.regs.get? .x12 = some c.output
  destAlign : c.output.toNat % 8 = 0
  destSpan : c.output.toNat + c.q.shift + (count c.q).toNat ≤ 2^64
  sourceSpan : ∀ a, c.borrowed a → c.heap.Contains a
  outputApart : ∀ a, c.payload a → ¬c.heap.Contains a ∧ ¬c.localMem.Contains a ∧ ¬c.receipt.Contains a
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
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
  requestSpan : c.input.toNat + 32 ≤ 2^64
  receiptValid : c.receipt.Valid
  distinct : ∀ a, c.heap.Contains a ∨ c.localMem.Contains a → ¬c.receipt.Contains a
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p s t → ∀ a, c.payload a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  readByte : ∀ t, Stable p s t → ∀ a, c.borrowed a →
    ReadAt (p.view t) t a (p.physical a) 1 (.Load .Data)
  unmaskedByte : ∀ t, Stable p s t → ∀ a, c.borrowed a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 42) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.ChunkTake.RISCV64
