import Requirements.PeerFindARM64Call

namespace Libp2p.PeerFind.ARM64
open Arm64
open MplexHeader (Disjoint)
open Discv5.Baseline (Region)

def below (sp : Address) := sp + 0xfffffffffffffff0#64

structure StackGrant (sp : Address) (m : Memory) : Prop where
  low : 16 ≤ sp.toNat
  high : sp.toNat + 160 ≤ 2^64
  aligned : sp.toNat % 16 = 0
  reads : ∀ i : Nat, i + 8 ≤ 152 → m.canRead (sp + BitVec.ofNat 64 i) 8 = true
  writes : ∀ i : Nat, i + 8 ≤ 152 → m.canWrite (sp + BitVec.ofNat 64 i) 8 = true
  nestedRead : m.canRead (below sp) 8 = true ∧ m.canRead (below sp + 8) 8 = true
  nestedWrite : m.canWrite (below sp) 8 = true ∧ m.canWrite (below sp + 8) 8 = true

structure CodeGrant (base sp : Address) (m : Memory) : Prop where
  self : HasImage base m
  comparison : ByteComparison.ARM64.ImageLoaded (compareAt base) m
  equality : ByteEquality.ARM64.ImageLoaded (ByteComparison.ARM64.callee (compareAt base)) m
  wrapperAway : Disjoint base 196 (below sp) 176
  comparisonAway : Disjoint (compareAt base) 92 (below sp) 176
  equalityAway : Disjoint (ByteComparison.ARM64.callee (compareAt base)) 144 (below sp) 176

structure IDGrant (sp p : Address) (m : Memory) : Prop where
  fit : Region.Valid ⟨p,48⟩
  aligned : p.toNat % 8 = 0
  reads : ∀ i < 48, m.canRead (p + BitVec.ofNat 64 i) 1 = true
  separate : Disjoint p 48 (below sp) 176

structure StoresID (m : Memory) (p len : Address) (id : PeerID) : Prop where
  bytes : ByteEquality.ARM64.snapshot m ⟨p,48⟩ = id.bytes
  length : len.toNat = id.length

structure Record (sp slot : Address) (m : Memory) (e : Entry) : Prop where
  tag : m.read32 (slot + 4#64) = e.occupancy
  readable : m.canRead (slot + 4#64) 4 = true
  tagApart : Disjoint (slot + 4#64) 4 (below sp) 176
  used : e.occupancy ≠ 0#32 →
    m.canRead (slot + 16#64) 8 = true ∧
    Disjoint (slot + 16#64) 8 (below sp) 176 ∧
    StoresID m (slot + 24#64) (m.read64 (slot + 16#64)) e.id ∧
    IDGrant sp (slot + 24#64) m

def Records (sp slot : Address) (m : Memory) : List Entry → Prop
  | [] => True
  | e :: es => Record sp slot m e ∧ Records sp (slot + 184#64) m es

end Libp2p.PeerFind.ARM64
