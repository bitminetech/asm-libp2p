import Requirements.StreamResetRISCV64Equal
import Requirements.HeapFreeRISCV64Equal
import Models.StreamFreeRISCV64
import Requirements.StreamFree
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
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



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-32
def Call.localMem (c : Call) : Region := ⟨c.frame,32⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,160⟩
def Call.nested (c : Call) : Region := ⟨c.frame-32,32⟩
def Call.queue (c : Call) : StreamReset.RISCV64.Call :=
  ⟨c.base-53568,c.state,c.request,c.frame,c.base+20,c.q.reset⟩
def Call.rpc (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-79312,c.state,c.request+8,c.frame,c.base+36,c.q.rpc⟩
def Call.props (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-79312,c.state,c.request+16,c.frame,c.base+52,c.q.proposals⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ ∃ i, i % 8 = 0 ∧ i+8 ≤ c.q.extent ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.localWord a ∨
    ∃ i, i % 8 = 0 ∧ i+8 ≤ 160 ∧ a = c.request+word i)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+8) c.state) (c.frame+16) c.request
def queued (c : Call) (p : Mapping) (s : Machine) :=
  StreamReset.RISCV64.result c.queue p (spills c p s)
def freed (c : Call) (p : Mapping) (s : Machine) :=
  HeapFree.expected (storeWord p) c.state c.q.rpc (queued c p s)
def released (c : Call) (p : Mapping) (s : Machine) :=
  HeapFree.expected (storeWord p) c.state c.q.proposals (freed c p s)
def retired (c : Call) (p : Mapping) (s : Machine) :=
  retire (storeWord p) c.state c.q (released c p s)
def unlinked (c : Call) (p : Mapping) (s : Machine) :=
  unlink (storeWord p) c.state c.q (retired c p s)
def detached (c : Call) (p : Mapping) (s : Machine) :=
  detach (storeWord p) c.state c.q (unlinked c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (StreamReset.RISCV64.marshal c.queue p) id id c.state c.q
    (StreamReset.RISCV64.spills c.queue p (spills c p s))
def Args (c : Call) (t : Machine) (pc lr state key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some state ∧ t.regs.get? .x11 = some key

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 64 ≤ c.stack.toNat
  heapValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  requestAligned : c.request.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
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
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  nestedValid : c.nested.Valid
  separate : ∀ a, c.nested.Contains a → ¬c.stateMem.Contains a
  nestedMap : ∀ i, i+8 ≤ 32 → ∀ j < 8,
    p.physical (address (c.frame-32+word i) j) = address (p.physical (c.frame-32+word i)) j
  heapMap : ∀ i, i+8 ≤ c.q.extent → i % 8 = 0 → ∀ j < 8,
    p.physical (address (c.state+word i) j) = address (p.physical (c.state+word i)) j
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  queueEven : (c.base-53568).toNat % 2 = 0
  freeEven : (c.base-79312).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  resetEntry : ∀ t : Machine, Stable p s t →
    Args c t c.queue.base c.queue.caller c.state c.request →
    t.mem = (spills c p s).mem → StreamReset.RISCV64.Boundary c.queue p t
  rpcEntry : ∀ t : Machine, Stable p s t →
    Args c t c.rpc.base c.rpc.caller c.state (c.request+8) →
    t.mem = (queued c p s).mem → HeapFree.RISCV64.Boundary c.rpc p t
  proposalsEntry : ∀ t : Machine, Stable p s t →
    Args c t c.props.base c.props.caller c.state (c.request+16) →
    t.mem = (freed c p s).mem → HeapFree.RISCV64.Boundary c.props p t

def event (base : Address) (i : Fin 76) (data : Option (Address × Nat) := none) : Observation :=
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

def startPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4]
def rpcPath (c : Call) : List Observation :=
  [event c.base 5 (some (c.frame+8,8)),
   event c.base 6 (some (c.frame+16,8)),
   event c.base 7,
   event c.base 8]
def propsPath (c : Call) : List Observation :=
  [event c.base 9 (some (c.frame+8,8)),
   event c.base 10 (some (c.frame+16,8)),
   event c.base 11,
   event c.base 12]
def restorePath (c : Call) : List Observation :=
  [event c.base 13 (some (c.frame+8,8)),
   event c.base 14 (some (c.frame+16,8)),
   event c.base 15 (some (c.request,8)),
   event c.base 16,
   event c.base 17 (some (c.request+64,8)),
   event c.base 18 (some (c.state+slot c.q+24,8)),
   event c.base 19 (some (c.request+72,8)),
   event c.base 20 (some (c.state+slot c.q+96,8)),
   event c.base 21 (some (c.request+80,8)),
   event c.base 22 (some (c.state+slot c.q+104,8)),
   event c.base 23 (some (c.request+88,8)),
   event c.base 24 (some (c.state+slot c.q,8)),
   event c.base 25 (some (c.request+40,8)),
   event c.base 26,
   event c.base 27 (some (c.request+96,8)),
   event c.base 28 (some (c.state+word (left c.q),8)),
   event c.base 29 (some (c.request+48,8)),
   event c.base 30]
def nextPath (c : Call) : List Observation :=
  [event c.base 31,
   event c.base 32 (some (c.request+104,8)),
   event c.base 33 (some (c.state+word (right c.q),8))]
def ownerPath (c : Call) : List Observation :=
  [event c.base 34 (some (c.request+32,8)),
   event c.base 35,
   event c.base 36 (some (c.request+112,8)),
   event c.base 37,
   event c.base 38 (some (c.state+word (conn c.q)+1528,8)),
   event c.base 39 (some (c.request+24,8)),
   event c.base 40 (some (c.request+120,8)),
   event c.base 41,
   event c.base 42,
   event c.base 43,
   event c.base 44,
   event c.base 45 (some (c.state+word (conn c.q)+1544,8)),
   event c.base 46 (some (c.request+128,8)),
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50,
   event c.base 51 (some (c.state+word (conn c.q)+1464,8)),
   event c.base 52 (some (c.request+56,8)),
   event c.base 53]
def gossipPath (c : Call) : List Observation :=
  [event c.base 54,
   event c.base 55 (some (c.request+136,8)),
   event c.base 56,
   event c.base 57,
   event c.base 58,
   event c.base 59,
   event c.base 60 (some (c.state+word (gossip c.q)+80,8)),
   event c.base 61 (some (c.request+152,8)),
   event c.base 62,
   event c.base 63,
   event c.base 64,
   event c.base 65 (some (c.state+word (gossip c.q)+72,8)),
   event c.base 66 (some (c.request+144,8)),
   event c.base 67,
   event c.base 68,
   event c.base 69,
   event c.base 70,
   event c.base 71 (some (c.state+word (gossip c.q)+88,8))]
def exitPath (c : Call) : List Observation :=
  [event c.base 72,
   event c.base 73 (some (c.frame,8)),
   event c.base 74,
   event c.base 75]

def SegmentAt (c : Call) := Segment c.base c.caller
def postPath (c : Call) :=
  restorePath c ++ (if word (right c.q) = 0 then [] else nextPath c) ++
  ownerPath c ++ (if word (gossip c.q) = 0 then [] else gossipPath c) ++ exitPath c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y z u v w, SegmentAt c s (startPath c) x ∧ StreamReset.RISCV64.Boundary c.queue p x ∧
    StreamReset.RISCV64.Run c.queue p x y ∧ SegmentAt c y (rpcPath c) z ∧
    HeapFree.RISCV64.Boundary c.rpc p z ∧ HeapFree.RISCV64.Run c.rpc z u ∧
    SegmentAt c u (propsPath c) v ∧ HeapFree.RISCV64.Boundary c.props p v ∧
    HeapFree.RISCV64.Run c.props v w ∧ SegmentAt c w (postPath c) t

end Libp2p.StreamFree.RISCV64
