import Models.PeerFindRISCV64Registers

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

open ByteComparison.RISCV64 (Backed writeRegions stackRegion jobAddress linkSlot callee sequentialTarget)
open ByteEquality.RISCV64 (snapshot)
open Copy.RISCV64 (UserRAM)
open VarintLength.RISCV64 (DecodeProfile OrdinaryWordWrite)

/-- Temporaries used by the lookup and the two linked callees. The saved
registers are restored separately at the return boundary. -/
def localRegister (r : Register) : Bool :=
  ByteComparison.RISCV64.localRegister r ||
    match r with
    | .x8 | .x9 | .x13 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
    | _ => false

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, localRegister r = false → t.regs.get? r = s.regs.get? r
  ram : RAMFrame p.ordinary s t
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

structure Frame (p : Placement) (writes : List Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ a, ¬Backed p writes a → t.mem[a.toNat]? = s.mem[a.toNat]?

structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (writes : List Region) : Prop where
  profile : ∀ t, Stable p initial t → DecodeProfile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  separateCode : ∀ r ∈ writes, ∀ a, r.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)

structure PeerSafe (p : Placement) (base : Address) (regions : List Region) (a : Address) : Prop where
  ordinary : p.ordinary a
  wrapperCode : ∀ x, (⟨base, executableExtent⟩ : Region).Contains x → p.physical x ≠ a
  nested : ByteComparison.RISCV64.PeerSafe p (compareAt base) regions a
  data : ∀ r ∈ regions, ∀ x, r.Contains x → p.physical x ≠ a

def SafeBatch (p : Placement) (base : Address) (regions : List Region) (peers : List Peer) : Prop :=
  ∀ peer ∈ peers, PeerSafe p base regions peer.1

inductive Observed (p : Placement) (base : Address) : List Event → Machine → Machine → Prop where
  | done (s : Machine) : Observed p base [] s s
  | step {i : Index} {tail : List Event} {s t u : Machine}
      (one : fetchedStep base i s t) (rest : Observed p base tail t u) :
      Observed p base (observation base i s :: tail) s u
  | comparator {job left right out : Address} {events tail : List Event} {s t u : Machine}
      (cmp : ByteComparison.RISCV64.Observed p (compareAt base) job left right out
        (resume base) events s t) (rest : Observed p base tail t u) :
      Observed p base (events ++ tail) s u

inductive Scheduled (p : Placement) (base : Address) :
    List (List Peer) → List Event → Machine → Machine → Prop where
  | done (s : Machine) (group : List Peer) : Scheduled p base [group] [] s (applyPeers s group)
  | step {i : Index} {is : List (List Peer)} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer}
      (fetched : fetchedStep base i (applyPeers s group) t)
      (observed : observation base i (applyPeers s group) = event)
      (rest : Scheduled p base is events t u) :
      Scheduled p base (group :: is) (event :: events) s u
  | comparator {events tail : List Event} {s t u : Machine} {groups remain : List (List Peer)}
      (cmp : ByteComparison.RISCV64.Scheduled p (compareAt base) (resume base)
        (groups ++ [[]]) events s t)
      (rest : Scheduled p base remain tail t u) :
      Scheduled p base (groups ++ remain) (events ++ tail) s u

structure Layout where
  p : Placement
  base : Address
  reads : List Region
  writes : List Region

def Layout.protectedData (l : Layout) := l.reads ++ l.writes

def Confined (l : Layout) (events : List Event) : Prop :=
  ∀ e ∈ events, (Span ⟨l.base, executableExtent⟩ e.1 4 ∨
    ByteComparison.RISCV64.CodeWithin (compareAt l.base) e.1) ∧
    ∀ a ∈ e.2, Within l.reads l.writes a

structure Code (l : Layout) (initial : Machine) : Prop where
  boundary : Boundary l.p initial l.base l.writes
  image : ImageMapped (l.p.view initial) l.base
  valid : (⟨l.base, executableExtent⟩ : Region).Valid
  even : l.base.toNat % 2 = 0

structure ReadGrant (l : Layout) (initial : Machine) (a : Address) (n : Nat) : Prop where
  within : ∃ r ∈ l.reads, Span r a n
  load : ∀ t, Stable l.p initial t → ReadAt (l.p.view t) t a (l.p.physical a) n (.Load .Data)
  mode : ∀ t, Stable l.p initial t → UserRAM t
  unmasked : ∀ t, Stable l.p initial t → (transform_effective_address (.Virtaddr a) (.Load .Data)).run t =
    .ok (.Virtaddr a) t
  aligned : a.toNat % n = 0

structure WriteGrant (l : Layout) (initial : Machine) (a : Address) : Prop where
  within : ∃ r ∈ l.writes, Span r a 8 ∧ ∀ b, r.Contains b → l.p.ordinary (l.p.physical b)
  store : ∀ t, Stable l.p initial t → OrdinaryWordWrite t a (l.p.physical a)
  aligned : a.toNat % 8 = 0
  contiguous : ∀ n < 8, l.p.physical (a + BitVec.ofNat 64 n) = l.p.physical a + BitVec.ofNat 64 n

def slot (sp : Address) (k : Nat) := sp + BitVec.ofNat 64 (8 * k)

def wordAt (l : Layout) (s : Machine) (a : Address) : Address := mappedBytes (l.p.view s) a 8

def savedReg : Nat → G
  | 0 => .x1
  | 1 => .x8
  | 2 => .x9
  | 3 => .x18
  | 4 => .x19
  | 5 => .x20
  | 6 => .x21
  | 7 => .x22
  | 8 => .x23
  | 9 => .x24
  | 10 => .x25
  | 11 => .x26
  | 12 => .x27
  | _ => .x1

/-- The stack frame contains thirteen spill slots and a separate comparator job. -/
structure Stack (l : Layout) (initial : Machine) (sp : Address) : Prop where
  read : ∀ k < 21, ReadGrant l initial (slot sp k) 8
  write : ∀ k < 21, WriteGrant l initial (slot sp k)
  separate : ∀ i < 21, ∀ j < 21, i ≠ j → ∀ x < 8, ∀ y < 8,
    l.p.physical (slot sp i + BitVec.ofNat 64 x) ≠ l.p.physical (slot sp j + BitVec.ofNat 64 y)

def Initialized (s : Machine) : Prop :=
  ∀ k < 13, ∃ v, (savedReg k).get s = some v

def PrivateInput (l : Layout) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, ∀ r ∈ l.writes, ∀ b, r.Contains b → l.p.physical b ≠ l.p.physical (a + BitVec.ofNat 64 i)

structure Field (l : Layout) (initial : Machine) (a : Address) (n : Nat)
    (value : BitVec (8*n)) : Prop where
  grant : ReadGrant l initial a n
  apart : PrivateInput l a n
  valueAt : mappedBytes (l.p.view initial) a n = value

structure Identifier (l : Layout) (initial : Machine) (a : Address) (id : PeerID) : Prop where
  aligned : a.toNat % 8 = 0
  valid : a.toNat + 48 ≤ 2^64
  apart : PrivateInput l a 48
  valueAt : snapshot l.p initial a 48 = id.bytes

def idLength (x : PeerID) := BitVec.ofNat 64 x.length

def cmpInputs (sp left right : Address) : List Region :=
  [⟨slot sp 14,40⟩,⟨left,48⟩,⟨right,48⟩]

def Fits (outer inner : List Region) : Prop :=
  ∀ r ∈ inner, ∃ q ∈ outer, ∀ a, r.Contains a → q.Contains a

/-- Platform permissions, loaded code and physical separation for a comparison.
The descriptor contents, argument registers and return value are proved separately. -/
structure CompareGrant (l : Layout) (initial : Machine) (sp left right : Address) : Prop where
  fetch : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.Boundary l.p t (compareAt l.base)
    (writeRegions sp (slot sp 20))
  leaf : ∀ t, Stable l.p initial t → ByteEquality.RISCV64.Boundary l.p t (callee (compareAt l.base))
    (cmpInputs sp left right) ⟨slot sp 20,8⟩
  loaded : ByteComparison.RISCV64.ImageMapped (l.p.view initial) (compareAt l.base)
  leafLoaded : ByteEquality.RISCV64.ImageMapped (l.p.view initial) (callee (compareAt l.base))
  codeApart : PrivateInput l (compareAt l.base) ByteComparison.RISCV64.image.length
  leafApart : PrivateInput l (callee (compareAt l.base)) ByteEquality.RISCV64.image.length
  valid : (⟨compareAt l.base,ByteComparison.RISCV64.executableExtent⟩ : Region).Valid
  leafValid : (⟨callee (compareAt l.base),ByteEquality.RISCV64.executableExtent⟩ : Region).Valid
  even : (compareAt l.base).toNat % 2 = 0
  outside : ∀ i, ByteComparison.RISCV64.sitePC (compareAt l.base) i ≠ resume l.base
  outsideLeaf : ∀ i, ByteEquality.RISCV64.sitePC (callee (compareAt l.base)) i ≠ resume l.base
  nestedReturn : ∀ i, ByteEquality.RISCV64.sitePC (callee (compareAt l.base)) i ≠
    sequentialTarget (compareAt l.base) 20
  jobFits : (slot sp 14).toNat + 40 ≤ 2^64
  outputFits : (slot sp 20).toNat + 8 ≤ 2^64
  descriptor : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.DescriptorAccess l.p t (slot sp 14)
  save : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.StackSave l.p (compareAt l.base) sp t
    (writeRegions sp (slot sp 20))
  result : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.MismatchOutput l.p t (slot sp 20)
    (writeRegions sp (slot sp 20))
  stackRead : ∀ t, Stable l.p initial t →
    ReadAt (l.p.view t) t (linkSlot sp) (l.p.physical (linkSlot sp)) 8 (.Load .Data)
  unmasked : ∀ t, Stable l.p initial t →
    (transform_effective_address (.Virtaddr (linkSlot sp)) (.Load .Data)).run t =
      .ok (.Virtaddr (linkSlot sp)) t
  user : ∀ t, Stable l.p initial t → UserRAM t
  privateStack : ∀ a, (stackRegion sp).Contains a → ∀ r ∈ cmpInputs sp left right,
    ∀ b, r.Contains b → l.p.physical a ≠ l.p.physical b
  privateJob : ∀ a, (stackRegion sp).Contains a → ∀ off : BitVec 12,
    off ∈ [0,8,16,24,32,40] → ∀ i < 8,
      l.p.physical a ≠ l.p.physical (jobAddress (slot sp 14) off + BitVec.ofNat 64 i)
  separateStack : ∀ a, (⟨slot sp 20,8⟩ : Region).Contains a → ∀ b,
    (stackRegion sp).Contains b → l.p.physical a ≠ l.p.physical b
  separateOutput : ∀ a, (⟨slot sp 20,8⟩ : Region).Contains a → ∀ r ∈ cmpInputs sp left right,
    ∀ b, r.Contains b → l.p.physical a ≠ l.p.physical b
  reads : Fits l.reads (⟨slot sp 14,48⟩ :: stackRegion sp :: cmpInputs sp left right)
  writes : Fits l.writes (writeRegions sp (slot sp 20))
  saved : ∀ k < 13, ∀ i < 8, ∀ r ∈ writeRegions sp (slot sp 20), ∀ a, r.Contains a →
    l.p.physical a ≠ l.p.physical (slot sp k + BitVec.ofNat 64 i)

structure Record (l : Layout) (initial : Machine) (sp cursor query : Address) (e : Entry) : Prop where
  tag : Field l initial (cursor + 4) 4 e.occupancy
  occupied : e.occupancy ≠ 0#32 →
    Field l initial (cursor + 16) 8 (idLength e.id) ∧
    Identifier l initial (cursor + 24) e.id ∧ CompareGrant l initial sp (cursor + 24) query

def Records (l : Layout) (initial : Machine) (sp cursor query : Address) : List Entry → Prop
  | [] => True
  | e :: es => Record l initial sp cursor query e ∧ Records l initial sp (cursor + 184) query es

structure ABI (l : Layout) (initial t : Machine) (top ra : Address) : Prop where
  pc : t.regs.get? .PC = some ra
  link : G.x1.get t = some ra
  stack : G.x2.get t = some top
  restored : ∀ k < 13, (savedReg k).get t = (savedReg k).get initial
  stable : Stable l.p initial t

end Libp2p.PeerFind.RISCV64
