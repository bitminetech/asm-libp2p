import Models.KeepOutboundRISCV64
import Models.ListOutboundRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Reference.KeepOutbound

namespace Libp2p.KeepOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open ListOutbound.RISCV64 (granulesAt)
open VarintLength.RISCV64 (patchWord applyPeerWrites)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement


structure Call where
  base : Address
  state : Address
  array : Address
  limits : Address
  stack : Address
  stop : Address
  extent : Nat
  start : Address
  count : Nat
  input : Input

def Call.frame (c : Call) : Address := c.stack - 128#64

def Call.slot (c : Call) (i : Fin 16) : Address := c.frame + BitVec.ofNat 64 (i.val * 8)

def Call.field (c : Call) (n : Nat) : Address := c.state + BitVec.ofNat 64 n

def Call.cell (c : Call) (i : Nat) := c.array + BitVec.ofNat 64 (4 * i)
def Call.flags (c : Call) (peer : Peer) :=
  c.state + c.start + peer.setWidth 64 * 184 + 72
def Call.leaf (c : Call) (resume : Address) : ListOutbound.RISCV64.Call :=
  ⟨outboundBase c.base, c.array, c.slot 14, c.state, c.slot 15, resume,
    c.extent, c.input.peers.length, 262144⟩

def wrapCode (c : Call) : Region := ⟨c.base, executableExtent⟩
def leafCode (c : Call) : Region := ⟨(outboundBase c.base), ListOutbound.RISCV64.executableExtent⟩
def stackRegion (c : Call) : Region := ⟨c.frame, 128⟩
def stateRegion (c : Call) : Region := ⟨c.state, c.extent⟩
def limitsRegion (c : Call) : Region := ⟨c.limits, 24⟩
def arrayRegion (c : Call) : Region := ⟨c.array, 262144⟩
def stopRegion (c : Call) : Region := ⟨c.stop, 2⟩

def regions (c : Call) : List Region :=
  [wrapCode c, leafCode c, stackRegion c, stateRegion c, limitsRegion c, arrayRegion c, stopRegion c]

def byteIn (r : Region) (i : Nat) := r.base + BitVec.ofNat 64 i

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x11 | .x12
  | .x13 | .x14 | .x15 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 | .x28 => true
  | _ => false

structure Preserved (s t : Machine) : Prop where
  regs : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Mapping) (s t : Machine) := Preserved s t ∧ RAMFrame p.ordinary s t

def Readable (c : Call) (address : Address) (n : Nat) : Prop :=
  Span (stackRegion c) address n ∨ Span (stateRegion c) address n ∨ Span (limitsRegion c) address n ∨ Span (arrayRegion c) address n

def Writable (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 16, a = c.slot i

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
  | x13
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
  | x28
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
  | .x13 => 13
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
  | .x28 => 28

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
  | .x13 => .x13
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
  | .x28 => .x28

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
  | .x13 => val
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
  | .x28 => val

def GPR.get (s : Machine) (r : GPR) (x : Address) : Prop :=
  s.regs.get? r.reg = some (r.cast x)

def frameReg (k : Fin 13) : GPR :=
  ([.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List GPR)[k.val]'(by exact k.isLt)

def regsKnown (s : Machine) (words : Fin 13 → Address) : Prop :=
  ∀ k, (frameReg k).get s (words k)

def Contents (c : Call) (p : Mapping) (s : Machine) (ps : List Peer) : Prop :=
  ∀ i v, ps[i]? = some v → mappedBytes (p.view s) (c.cell i) 4 = v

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
  callee : ListOutbound.RISCV64.ImageMapped (p.view s) (outboundBase c.base)
  codeEven : c.base.toNat % 2 = 0
  calleeEven : (outboundBase c.base).toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnExecutable : p.executable c.stop
  stackAligned : c.stack.toNat % 16 = 0
  stackExtent : 128 ≤ c.stack.toNat
  stateAligned : c.state.toNat % 8 = 0
  arrayAligned : c.array.toNat % 8 = 0
  limitsAligned : c.limits.toNat % 8 = 0
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  array : s.regs.get? .x10 = some c.array
  limits : s.regs.get? .x11 = some c.limits
  state : s.regs.get? .x12 = some c.state
  link : s.regs.get? .x1 = some c.stop
  saved : regsKnown s saved
  listSize : c.input.peers.length ≤ c.count
  peers : ∀ v ∈ c.input.peers, v.toNat < c.count
  layout : PeerAt.Layout c.extent c.start.toNat c.count
  held : (word p s c.limits).toNat = c.input.kept
  size : (word p s (c.limits+8)).toNat = c.input.peers.length
  quota : (word p s (c.limits+16)).toNat = c.input.quota
  total : (word p s c.state).toNat = c.extent
  table : word p s (c.state+1328) = c.start
  peerCount : (word p s (c.state+1328+8)).toNat = c.count
  directions : ∀ v ∈ c.input.peers, ListOutbound.outbound (word p s (c.flags v)) = c.input.outbound v
  list : Contents c p s c.input.peers
  writeCell : ∀ t, Stable p s t → ∀ i < c.input.peers.length,
    MuxRst.RISCV64.OrdinaryU32Write t (c.cell i) (p.physical (c.cell i))
  cellContiguous : ∀ i < c.input.peers.length, ∀ j < 4,
    p.physical (c.cell i + BitVec.ofNat 64 j) = p.physical (c.cell i) + BitVec.ofNat 64 j
  cellOrdinary : ∀ i < c.input.peers.length, ∀ j < 4, p.ordinary (p.physical (c.cell i) + BitVec.ofNat 64 j)
  profile : ∀ t, Stable p s t → ListOutbound.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span (wrapCode c) a n ∨ Span (leafCode c) a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  readable : ∀ i < c.extent, p.readable (c.field i)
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

def dataAccess (s : Machine) (r : BitVec 5) (disp : BitVec 12) (size : Nat) (write : Bool) :
    Option (Bool × Address × Nat) :=
  match (LeanRV64D.Functions.rX_bits (.Regidx r)).run s with
  | .ok ptr _ => some (write, ptr + disp.signExtend 64, size)
  | .error .. => none

structure Observation where
  pc : Address
  granules : List (Address × Nat)
  data : Option (Bool × Address × Nat)

def childEvent (c : Call) (e : ListOutbound.RISCV64.Observation) : Observation :=
  ⟨e.pc,e.granules,e.data.map fun d => (decide (e.pc = outboundBase c.base + 30),d)⟩

def observed (base : Address) (i : Fin 83) (s : Machine) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding,
    match (siteAt i).scalar with
    | .LOAD (disp, .Regidx r, _, _, size) =>
      dataAccess s r disp size false
    | .STORE (disp, _, .Regidx r, size) =>
      dataAccess s r disp size true
    | _ => none⟩

def eventAt (c : Call) (i : Fin 83) : Observation :=
  ⟨sitePC c.base i, granulesAt (sitePC c.base i) (siteAt i).encoding,
    if h : 1 ≤ i.val ∧ i.val ≤ 13 then some (true, c.slot ⟨i.val - 1, by omega⟩, 8)
    else if h : 68 ≤ i.val ∧ i.val ≤ 80 then some (false, c.slot ⟨i.val - 68, by omega⟩, 8)
    else match i.val with
      | 16 => some (false, c.limits, 8)
      | 17 => some (false, c.limits+8, 8)
      | 18 => some (false, c.limits+16, 8)
      | 24 | 38 | 48 => some (true, c.slot 14, 8)
      | 30 | 44 | 54 => some (false, c.slot 15, 8)
      | _ => none⟩

inductive Step (c : Call) : Machine → Observation → Machine → Prop
  | caller {s t} (before : s.regs.get? .PC ≠ some c.stop) (i : Fin 83)
    (executed : fetchedStep c.base i s t) : Step c s (observed c.base i s) t
  | callee {s t e resume} (before : s.regs.get? .PC ≠ some c.stop)
    (executed : ListOutbound.RISCV64.Step (outboundBase c.base) resume e s t) : Step c s (childEvent c e) t

inductive Run (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Run c s [] s
  | next {s t u e events} : Step c s e t → Run c t events u → Run c s (e :: events) u

inductive Interleaves (c : Call) (p : Mapping) : Machine → List Observation → List (List (Address × BitVec 8)) → Machine → Prop
  | done (s : Machine) (writes : List (Address × BitVec 8)) :
    s.regs.get? .PC = some c.stop → Interleaves c p s [] [writes] (applyPeerWrites s writes)
  | next {s t u e events batch slots} :
    Step c (applyPeerWrites s batch) e t → Interleaves c p t events slots u →
    Interleaves c p s (e :: events) (batch :: slots) u

end Libp2p.KeepOutbound.RISCV64
