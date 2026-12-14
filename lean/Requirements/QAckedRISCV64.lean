import Models.QAckedRISCV64
import Models.QStreamOfRISCV64Schedule
import Reference.QAcked

namespace Libp2p.QAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine Encoding)
open QStreamOf.RISCV64 (Observation granulesAt)
open VarintLength.RISCV64 (patchWord applyPeerWrites)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

variable [placement : Placement]

structure Call where
  base : Address
  state : Address
  ack : Address
  stack : Address
  stop : Address
  lookup : QStreamOf.Lookup

def Call.frame (c : Call) : Address := c.stack - 128#64

def Call.slot (c : Call) (i : Fin 16) : Address := c.frame + BitVec.ofNat 64 (i.val * 8)

def Call.field (c : Call) (n : Nat) : Address := c.state + BitVec.ofNat 64 n

def Call.flight (c : Call) : Address := c.field (c.lookup.slot + flightField)

def Call.leaf (c : Call) : QStreamOf.RISCV64.Call :=
  ⟨QAcked.RISCV64.leaf c.base, c.state, c.slot 14, c.slot 15, c.base + 46#64, c.lookup⟩

def wrapCode (c : Call) : Region := ⟨c.base, executableExtent⟩
def leafCode (c : Call) : Region := ⟨c.leaf.base, QStreamOf.RISCV64.executableExtent⟩
def stackRegion (c : Call) : Region := ⟨c.frame, 128⟩
def stateRegion (c : Call) : Region := ⟨c.state, c.lookup.extent⟩
def ackRegion (c : Call) : Region := ⟨c.ack, ackBytes⟩
def stopRegion (c : Call) : Region := ⟨c.stop, 2⟩

def regions (c : Call) : List Region :=
  [wrapCode c, leafCode c, stackRegion c, stateRegion c, ackRegion c, stopRegion c]

def byteIn (r : Region) (i : Nat) := r.base + BitVec.ofNat 64 i

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x11 | .x12
  | .x13 | .x14 | .x15 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

structure Preserved (s t : Machine) : Prop where
  regs : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Mapping) (s t : Machine) := Preserved s t ∧ RAMFrame p.ordinary s t

def Readable (c : Call) (address : Address) (n : Nat) : Prop :=
  Span (stackRegion c) address n ∨ Span (stateRegion c) address n ∨ Span (ackRegion c) address n

def Writable (c : Call) (a : Address) : Prop :=
  (∃ i : Fin 16, a = c.slot i) ∨ (c.lookup.result ≠ 0 ∧ a = c.flight)

def PeerSafe (c : Call) (p : Mapping) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ region ∈ regions c, ∀ i < region.size, p.physical (byteIn region i) ≠ a

def word (p : Mapping) (s : Machine) (a : Address) : BitVec 64 :=
  mappedBytes (p.view s) a 8

inductive GPR where
  | x1
  | x2
  | x5
  | x6
  | x7
  | x8
  | x9
  | x10
  | x11
  | x12
  | x18
  | x19
  | x20
  | x21
  | x22
  | x23
  | x24
  | x25
  | x26
  | x27
  deriving DecidableEq

def GPR.idx : GPR → BitVec 5
  | .x1 => 1
  | .x2 => 2
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27

def GPR.reg : GPR → Register
  | .x1 => .x1
  | .x2 => .x2
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x8 => .x8
  | .x9 => .x9
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x18 => .x18
  | .x19 => .x19
  | .x20 => .x20
  | .x21 => .x21
  | .x22 => .x22
  | .x23 => .x23
  | .x24 => .x24
  | .x25 => .x25
  | .x26 => .x26
  | .x27 => .x27

def GPR.cast (r : GPR) (val : Address) : RegisterType r.reg :=
  match r with
  | .x1 => val
  | .x2 => val
  | .x5 => val
  | .x6 => val
  | .x7 => val
  | .x8 => val
  | .x9 => val
  | .x10 => val
  | .x11 => val
  | .x12 => val
  | .x18 => val
  | .x19 => val
  | .x20 => val
  | .x21 => val
  | .x22 => val
  | .x23 => val
  | .x24 => val
  | .x25 => val
  | .x26 => val
  | .x27 => val

def GPR.get (s : Machine) (r : GPR) (x : Address) : Prop :=
  s.regs.get? r.reg = some (r.cast x)

def frameReg (k : Fin 13) : GPR :=
  ([.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List GPR)[k.val]'(by exact k.isLt)

def regsKnown (s : Machine) (words : Fin 13 → Address) : Prop :=
  ∀ k, (frameReg k).get s (words k)

structure Entry (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) : Prop where
  valid : ∀ r ∈ regions c, r.Valid
  physicalSeparate : ∀ r ∈ regions c, ∀ u ∈ regions c, r ≠ u →
    ∀ i < r.size, ∀ j < u.size, p.physical (byteIn r i) ≠ p.physical (byteIn u j)
  virtSeparate : ∀ r ∈ regions c, ∀ u ∈ regions c, r ≠ u → ∀ i < r.size, ∀ j < u.size,
    byteIn r i ≠ byteIn u j
  regionDistinct : (regions c).Nodup
  injective : ∀ r ∈ regions c, ∀ i < r.size, ∀ j < r.size,
    p.physical (byteIn r i) = p.physical (byteIn r j) → i = j
  code : ImageMapped (p.view s) c.base
  callee : QStreamOf.RISCV64.ImageMapped (p.view s) c.leaf.base
  codeEven : c.base.toNat % 2 = 0
  calleeEven : c.leaf.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnExecutable : p.executable c.stop
  stackAligned : c.stack.toNat % 16 = 0
  stackExtent : 128 ≤ c.stack.toNat
  stateAligned : c.state.toNat % 8 = 0
  ackAligned : c.ack.toNat % 8 = 0
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  input : s.regs.get? .x10 = some c.ack
  state : s.regs.get? .x11 = some c.state
  link : s.regs.get? .x1 = some c.stop
  saved : regsKnown s saved
  handleWord : word p s c.ack = c.lookup.handle
  countWord : word p s c.leaf.countAddress = BitVec.ofNat 64 c.lookup.geometry.count
  startWord : word p s c.leaf.startAddress = BitVec.ofNat 64 c.lookup.geometry.start
  mapWord : word p s c.leaf.mapFieldAddress = BitVec.ofNat 64 c.lookup.map
  indexWord : c.lookup.key < c.lookup.geometry.count →
    mappedBytes (p.view s) c.leaf.mapAddress 4 = c.lookup.index
  liveWord : c.lookup.index.toNat < c.lookup.geometry.count →
    mappedBytes (p.view s) c.leaf.liveAddress 4 = c.lookup.live
  idWord : c.lookup.index.toNat < c.lookup.geometry.count → c.lookup.live ≠ 0 →
    word p s c.leaf.idAddress = c.lookup.id
  profile : ∀ t, Stable p s t → QStreamOf.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span (wrapCode c) a n ∨ Span (leafCode c) a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  readable : ∀ i < c.lookup.extent, p.readable (c.field i)
  stackReadable : ∀ i < 128, p.readable (c.frame + BitVec.ofNat 64 i)
  read : ∀ t, Stable p s t → ∀ a n, (n = 4 ∨ n = 8) → Readable c a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, Writable c a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, Writable c a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, Writable c a → ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i)

def stored (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) : Machine :=
  ((List.finRange 13).foldl (fun t i => patchWord t (p.physical (c.slot ⟨i.val, by omega⟩)) (saved i)) s)

def withInput (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) : Machine :=
  patchWord (stored c p s saved) (p.physical (c.slot 14)) c.lookup.handle

def withOffset (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) : Machine :=
  patchWord (withInput c p s saved) (p.physical (c.slot 15)) (BitVec.ofNat 64 c.lookup.result)

def referenceState (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) : Machine :=
  match changedWord c.lookup (word p s c.flight) (word p s (c.ack + 8#64)) with
  | none => withOffset c p s saved
  | some (offset, value) => patchWord (withOffset c p s saved) (p.physical (c.field offset)) value

def dataAccess (s : Machine) (r : BitVec 5) (disp : BitVec 12) (size : Nat) (write : Bool) :
    Option (Bool × Address × Nat) :=
  match (LeanRV64D.Functions.rX_bits (.Regidx r)).run s with
  | .ok ptr _ => some (write, ptr + disp.signExtend 64, size)
  | .error .. => none

def observed (base : Address) (i : Fin 48) (s : Machine) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding,
    match (siteAt i).scalar with
    | .LOAD (disp, .Regidx r, _, _, size) =>
      dataAccess s r disp size false
    | .STORE (disp, _, .Regidx r, size) =>
      dataAccess s r disp size true
    | _ => none⟩

def eventAt (c : Call) (i : Fin 48) : Observation :=
  ⟨sitePC c.base i, granulesAt (sitePC c.base i) (siteAt i).encoding,
    if h : 1 ≤ i.val ∧ i.val ≤ 13 then some (true, c.slot ⟨i.val - 1, by omega⟩, 8)
    else if h : 33 ≤ i.val ∧ i.val ≤ 45 then some (false, c.slot ⟨i.val - 33, by omega⟩, 8)
    else match i.val with
      | 16 => some (false, c.ack, 8)
      | 17 => some (true, c.slot 14, 8)
      | 22 => some (false, c.slot 15, 8)
      | 25 => some (false, c.flight, 8)
      | 26 => some (false, c.ack + 8#64, 8)
      | 31 => some (true, c.flight, 8)
      | _ => none⟩

def setupPath : List (Fin 48) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def finishPath (c : Call) : List (Fin 48) :=
  [22,23] ++ (if c.lookup.result = 0 then [] else [24,25,26,27,28,29,30,31]) ++
    [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]

def trace (c : Call) : List Observation :=
  setupPath.map (eventAt c) ++ (QStreamOf.RISCV64.path c.leaf).map (QStreamOf.RISCV64.expectedEvent c.leaf) ++
    (finishPath c).map (eventAt c)

inductive Step (c : Call) : Machine → Observation → Machine → Prop
  | caller {s t} (before : s.regs.get? .PC ≠ some c.stop) (i : Fin 48)
    (executed : fetchedStep c.base i s t) : Step c s (observed c.base i s) t
  | callee {s t e} (before : s.regs.get? .PC ≠ some c.stop)
    (executed : QStreamOf.RISCV64.Step c.leaf.base c.leaf.stop e s t) : Step c s e t

inductive Run (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Run c s [] s
  | next {s t u e events} : Step c s e t → Run c t events u → Run c s (e :: events) u

inductive Interleaves (c : Call) (p : Mapping) : Machine → List Observation → List (List (Address × BitVec 8)) → Machine → Prop
  | done (s : Machine) (writes : List (Address × BitVec 8)) :
    s.regs.get? .PC = some c.stop → Interleaves c p s [] [writes] (applyPeerWrites s writes)
  | next {s t u e events batch slots} :
    Step c (applyPeerWrites s batch) e t → Interleaves c p t events slots u →
    Interleaves c p s (e :: events) (batch :: slots) u

end Libp2p.QAcked.RISCV64
