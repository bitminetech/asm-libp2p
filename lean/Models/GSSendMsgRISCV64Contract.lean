import Models.GSRpcRISCV64Contract
import Models.GSPushRISCV64Contract
import Requirements.MsPutRISCV64Equal
import Models.GSAllocRISCV64Contract
import Models.GSSendMsgRISCV64
import Requirements.GSSendMsg
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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


def Call.arg (c : Call) : Region := ⟨c.input,72⟩
def Call.heap (c : Call) : Region := ⟨c.state,c.q.heap.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-32
def Call.localMem (c : Call) : Region := ⟨c.frame,32⟩

def Call.origin (c : Call) := GSSendMsg.address c.state c.q
def Call.payload (c : Call) (a : Address) := ∃ i < (GSSendMsg.payload c.q).length, a = address c.origin i
def Call.reserve (c : Call) : GSRpc.RISCV64.Call :=
  ⟨c.base+39440,c.state,c.input,c.frame,c.base+84,rpc c.q⟩
def Call.publish (c : Call) : GSPush.RISCV64.Call :=
  ⟨c.base-784,c.state,c.input,c.frame,c.base+316,c.q.push⟩

def Call.owned (c : Call) (a : Address) := c.heap.Contains a ∨ c.localMem.Contains a ∨ c.arg.Contains a
def Call.full (c : Call) (a : Address) := c.owned a ∨ c.reserve.owned a ∨ c.publish.owned a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.reserve.text.Contains a ∨ c.reserve.leaf.text.Contains a ∨
    c.publish.text.Contains a ∨ c.publish.leaf.text.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  (a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16) ∨
  (a = c.input ∨ a = c.input+8 ∨ a = c.input+16 ∨ a = c.input+24 ∨ a = c.input+56) ∨
  ∃ i, GSAlloc.Slot c.q.heap i ∧ a = c.state+word i
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.input+40 ∨ a = c.input+48 ∨ a = c.input+64)
def Call.sourceByte (c : Call) (a : Address)  :=
  (∃ i < c.q.name.length, a = address (source c.state c.q) i) ∨
  (∃ i < c.q.content.length, a = address (dataPtr c.state c.q) i)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ n = 1 ∧ (c.payload a ∨ c.sourceByte a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state) (c.frame+16) c.input

def buffered (c : Call) (p : Mapping) (s : Machine) :=
  spills c p s
def sized (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (buffered c p s) (c.input+16) (rpc c.q).length
def saved (c : Call) (p : Mapping) (s : Machine) :=
  prepare (storeWord p) c.input c.q (spills c p s)
def allocated (c : Call) (p : Mapping) (s : Machine) :=
  GSRpc.RISCV64.result c.reserve p (saved c p s)
def bytes (c : Call) (p : Mapping) (s : Machine) :=
  GSRpc.emit (MsPut.RISCV64.writeByte p) c.origin (allocated c p s) (payload c.q)
def filled (c : Call) (p : Mapping) (s : Machine) :=
  fill (storeWord p) (MsPut.RISCV64.writeByte p) c.state c.input c.q (allocated c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (MsPut.RISCV64.writeByte p)
    (GSRpc.RISCV64.result c.reserve p) (GSPush.RISCV64.result c.publish p)
    c.state c.input c.q (spills c p s)

structure ReserveLayout (c : GSRpc.RISCV64.Call) (p : Mapping) (s : Machine) : Prop where
  textValid : c.text.Valid
  leafValid : c.leaf.text.Valid
  frameValid : c.localMem.Valid
  space : 32 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : GSRpc.RISCV64.ImageMapped (p.view s) c.base
  callee : GSAlloc.RISCV64.ImageMapped (p.view s) c.leaf.base
  leafEven : c.leaf.base.toNat % 2 = 0
  resumeEven : Sail.BitVec.access c.leaf.caller 0 = 0#1
  resumeOutside : ∀ site ∈ GSAlloc.RISCV64.sites, c.leaf.base + word site.offset ≠ c.leaf.caller
  resume : p.executable c.leaf.caller
  disjoint : ∀ a, c.heap.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ GSRpc.RISCV64.sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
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

structure PublishLayout (c : GSPush.RISCV64.Call) (p : Mapping) (s : Machine) : Prop where
  textValid : c.text.Valid
  leafValid : c.leaf.text.Valid
  frameValid : c.localMem.Valid
  space : 16 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : GSPush.RISCV64.ImageMapped (p.view s) c.base
  callee : HeapFree.RISCV64.ImageMapped (p.view s) c.leaf.base
  leafEven : c.leaf.base.toNat % 2 = 0
  resumeEven : Sail.BitVec.access c.leaf.caller 0 = 0#1
  resumeOutside : ∀ site ∈ HeapFree.RISCV64.sites, c.leaf.base + word site.offset ≠ c.leaf.caller
  resume : p.executable c.leaf.caller
  disjoint : ∀ a, c.heap.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ GSPush.RISCV64.sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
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
  requestSpan : c.input.toNat + 16 ≤ 2^64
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
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 32 ≤ c.stack.toNat
  heapValid : c.heap.Valid
  argValid : c.arg.Valid
  image : ImageMapped (p.view s) c.base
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
  writeByte : place c.q ≠ 0 → ∀ t, Stable p s t → ∀ a, c.payload a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

  content : Content (p.view s).byteAt c.state c.q
  name : Name (p.view s).byteAt c.state c.q
  afterReserve : place c.q ≠ 0 →
    loadWord p (allocated c p s) (topicSlot c.state c.q+16) = count c.q ∧
    Name (p.view (allocated c p s)).byteAt c.state c.q ∧
    Content (p.view (allocated c p s)).byteAt c.state c.q
  readByte : ∀ t, Stable p s t → ∀ a, c.sourceByte a →
    ReadAt (p.view t) t a (p.physical a) 1 (.Load .Data)
  byteUnmasked : ∀ t, Stable p s t → ∀ a, c.sourceByte a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  topicSeparate : ∀ x, c.reserve.owned x → ¬∃ j : Fin 8, x = (c.input+48) + BitVec.ofNat 64 j.val
  dataSeparate : ∀ x, c.reserve.owned x → ¬∃ j : Fin 8, x = (c.input+64) + BitVec.ofNat 64 j.val
  innerSeparate : ∀ x, c.reserve.owned x → ¬∃ j : Fin 8, x = (c.input+56) + BitVec.ofNat 64 j.val
  reserveLayout : ReserveLayout c.reserve p s
  publishLayout : PublishLayout c.publish p s
  metadata : place c.q ≠ 0 →
    Metadata (loadWord p (filled c p s)) c.state c.q.push
  separate : ∀ x, c.reserve.owned x ∨ c.publish.owned x → ¬c.localMem.Contains x
  peerSeparate : ∀ x, c.reserve.owned x → ¬∃ j : Fin 8, x = (c.input+40) + BitVec.ofNat 64 j.val
  fullInjective : ∀ a b, c.full a → c.full b → p.physical a = p.physical b → a = b
  fullApart : ∀ a, c.full a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 83) (data : Option (Address × Nat) := none) : Observation :=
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

end Libp2p.GSSendMsg.RISCV64
