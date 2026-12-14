import Models.PeerFindRISCV64Contract

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

/-- Addresses are supplied by the caller. The peer count is bounded by the
actual extent of State. The last 16 bytes below the frame belong to compare. -/
structure Args where
  node : Address
  query : Address
  size : Address
  out : Address
  top : Address
  extent : Nat
  table : Nat

def Args.sp (a : Args) := a.top - 176
def Args.stackRegion (a : Args) : Region := ⟨a.top - 192,192⟩

structure Invocation (l : Layout) (a : Args) (ra : Address) (id : PeerID)
    (entries : List Entry) (s : Machine) : Prop where
  code : Code l s
  pc : s.regs.get? .PC = some (sitePC l.base 0)
  returnPC : G.x1.get s = some ra
  returnEven : Sail.BitVec.access ra 0 = 0#1
  stackTop : G.x2.get s = some a.top
  stackAlign : a.top.toNat % 16 = 0
  stackRoom : 192 ≤ a.top.toNat
  registers : Initialized s
  node : G.x10.get s = some a.node
  query : G.x11.get s = some a.query
  size : G.x12.get s = some a.size
  out : G.x13.get s = some a.out
  layout : Geometry a.node.toNat a.extent a.table entries.length
  sizeFits : a.size.toNat + 8 ≤ 2^64
  outFits : a.out.toNat + 8 ≤ 2^64
  reads : l.reads = [⟨a.node,a.extent⟩,⟨a.query,48⟩,⟨a.size,8⟩,a.stackRegion]
  writes : l.writes = [a.stackRegion,⟨a.out,8⟩]
  stack : Stack l s a.sp
  stateLoan : PrivateInput l a.node a.extent
  input : Identifier l s a.query id
  length : Field l s a.size 8 (idLength id)
  offset : Field l s (a.node + 1328) 8 (BitVec.ofNat 64 a.table)
  count : Field l s (a.node + 1336) 8 (BitVec.ofNat 64 entries.length)
  rows : Records l s a.sp (a.node + BitVec.ofNat 64 a.table) a.query entries
  output : WriteGrant l s a.out
  separate : ∀ x < 8, ∀ b, a.stackRegion.Contains b →
    l.p.physical (a.out + BitVec.ofNat 64 x) ≠ l.p.physical b

def ResultOK (l : Layout) (a : Args) (id : PeerID) (es : List Entry) (t : Machine) : Prop :=
  G.x10.get t = some 0 ∧ wordAt l t a.out = BitVec.ofNat 64 (reference id a.table es)

def Preserves (l : Layout) (s t : Machine) (addr : Address) (n : Nat) : Prop :=
  ∀ i < n, (l.p.view t).byteAt (addr + BitVec.ofNat 64 i) =
    (l.p.view s).byteAt (addr + BitVec.ofNat 64 i)

def prefixBytes (id : PeerID) :=
  EthLib.Base.readBytes id.bytes 0 id.length (by simpa [id.sizeFits] using id.lengthFits)

structure SameID (x y : PeerID) : Prop where
  length : x.length = y.length
  bytes : (prefixBytes x).toArray = (prefixBytes y).toArray

def SameRecords : List Entry → List Entry → Prop
  | [], [] => True
  | x :: xs, y :: ys =>
    (x.occupancy = 0#32 ↔ y.occupancy = 0#32) ∧
    (x.occupancy ≠ 0#32 → SameID x.id y.id) ∧ SameRecords xs ys
  | _, _ => False

def ReferenceClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ ResultOK l a id es t

def ABIClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ ABI l s t a.top ra

def MemoryClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ Confined l events ∧ Frame l.p l.writes s t ∧
    Preserves l s t a.node a.extent ∧ Preserves l s t a.query 48 ∧ Preserves l s t a.size 8

def TerminationClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ t.regs.get? .PC = some ra ∧
    events.length ≤ 490 * es.length + 40

def ConcurrencyClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ ResultOK l a id es t ∧ ABI l s t a.top ra ∧
    ∀ groups : List (List Peer), groups.length = events.length + 1 →
      SafeBatch l.p l.base l.protectedData groups.flatten →
      Scheduled l.p l.base groups events s (applyPeers t groups.flatten) ∧
      ResultOK l a id es (applyPeers t groups.flatten) ∧ ABI l s (applyPeers t groups.flatten) a.top ra

def PublicTraceClaim : Prop :=
  ∀ l a ra rb x y xs ys s t, Invocation l a ra x xs s → Invocation l a rb y ys t →
  SameID x y → SameRecords xs ys →
  ∃ u v events, Observed l.p l.base events s u ∧ Observed l.p l.base events t v ∧
    wordAt l u a.out = wordAt l v a.out

def DisclosureClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ ResultOK l a id es t ∧
    Frame l.p l.writes s t ∧ ABI l s t a.top ra

def TimingClaim : Prop :=
  sites.all (fun site => ByteEquality.RISCV64.timingSafe site.scalar) = true ∧
  ByteComparison.RISCV64.sites.all (fun site => ByteEquality.RISCV64.timingSafe site.scalar) = true ∧
  ByteEquality.RISCV64.sites.all (fun site => ByteEquality.RISCV64.timingSafe site.scalar) = true ∧
  TerminationClaim

def EffectsClaim : Prop :=
  ∀ l a ra id es s, Invocation l a ra id es s →
  ∃ t events, Observed l.p l.base events s t ∧ Frame l.p l.writes s t ∧
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.PeerFind.RISCV64
