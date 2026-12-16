import Requirements.MsPutRISCV64Equal
import Models.GSAllocRISCV64Contract
import Models.GSRpcRISCV64
import Requirements.GSRpc
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.GSRpc.RISCV64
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


def Call.arg (c : Call) : Region := ⟨c.input,40⟩
def Call.heap (c : Call) : Region := ⟨c.state,c.q.heap.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-32
def Call.localMem (c : Call) : Region := ⟨c.frame,32⟩
def Call.origin (c : Call) := start c.state c.q
def Call.payload (c : Call) (a : Address) := ∃ i < (header c.q).length, a = address c.origin i
def Call.leaf (c : Call) : GSAlloc.RISCV64.Call :=
  ⟨c.base-1376,c.state,c.input,c.frame,c.base+64,c.q.heap⟩
def Call.owned (c : Call) (a : Address) := c.heap.Contains a ∨ c.localMem.Contains a ∨ c.arg.Contains a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.leaf.text.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  (a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16) ∨
  (a = c.input ∨ a = c.input+8 ∨ a = c.input+32) ∨
  ∃ i, GSAlloc.Slot c.q.heap i ∧ a = c.state+word i
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.input+16 ∨ a = c.input+24)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ n = 1 ∧ c.payload a
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.input
def buffered (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.input+32) (body c.q)
def saved (c : Call) (p : Mapping) (s : Machine) :=
  prepare (storeWord p) c.input c.q (spills c p s)
def allocated (c : Call) (p : Mapping) (s : Machine) :=
  GSAlloc.expected (storeWord p) c.state c.input c.q.heap (saved c p s)
def encoded (c : Call) (p : Mapping) (s : Machine) :=
  encode (MsPut.RISCV64.writeByte p) c.state c.q (allocated c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (MsPut.RISCV64.writeByte p) id c.state c.input c.q (spills c p s)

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
  space : 32 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : ImageMapped (p.view s) c.base
  callee : GSAlloc.RISCV64.ImageMapped (p.view s) c.leaf.base
  leafEven : c.leaf.base.toNat % 2 = 0
  resumeEven : Sail.BitVec.access c.leaf.caller 0 = 0#1
  resumeOutside : ∀ site ∈ GSAlloc.RISCV64.sites, c.leaf.base + word site.offset ≠ c.leaf.caller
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
  distinct : ∀ a, c.heap.Contains a ∨ c.localMem.Contains a → ¬c.arg.Contains a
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
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 52) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.GSRpc.RISCV64
