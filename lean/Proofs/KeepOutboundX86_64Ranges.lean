import Requirements.KeepOutboundX86_64Entry
import Proofs.KeepOutboundX86_64Call
import Proofs.KeepOutboundSimulation

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
theorem stackByte {k : Nat} (hk : k < 15) {a : Val} (ha : Span (c.slot k) 8 a) :
    StackByte c a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨8*k+i,by omega,by rw [Context.slot,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem listByte {k : Nat} (hk : k < c.input.peers.length) (ha : Span (c.cell k) 4 a) :
    ListByte c a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨4*k+i,by omega,by rw [Context.cell,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem bounded (e : Entry c s) : c.input.peers.length ≤ 65535 :=
  Nat.le_trans e.listSize e.layout.countBound

theorem inArray (e : Entry c s) (h : ListByte c a) : Span c.array 262144 a := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by have := bounded e;omega,rfl⟩

theorem stackApart {k l : Nat} (hk : k < 15) (hl : l < 15) (ne : k ≠ l)
    (i j : Fin 8) :
    c.slot k + BitVec.ofNat 64 i.val ≠ c.slot l + BitVec.ofNat 64 j.val := by
  rw [Context.slot,Context.slot,BitVec.add_assoc,BitVec.add_assoc,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.stack).mp eq)
  have := i.isLt
  have := j.isLt
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem cellApart (e : Entry c s) {k l : Nat} (hk : k < c.input.peers.length)
    (hl : l < c.input.peers.length) (ne : k ≠ l) (i j : Fin 4) :
    c.cell k + BitVec.ofNat 64 i.val ≠ c.cell l + BitVec.ofNat 64 j.val := by
  rw [Context.cell,Context.cell,BitVec.add_assoc,BitVec.add_assoc,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.array).mp eq)
  have := bounded e
  have := i.isLt
  have := j.isLt
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem stackAligned (e : Entry c s) (k : Nat) : (c.slot k).toNat % 8 = 0 := by
  rw [Context.slot,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have := e.frameAligned
  omega

theorem stackFits (e : Entry c s) {k : Nat} (hk : k < 15) : (c.slot k).toNat + 8 ≤ 2^64 := by
  have := e.stackSpan
  rw [Context.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*k < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem nodeField {k : Nat} (sp : k + 8 ≤ c.extent)
    (ha : Span (c.node + BitVec.ofNat 64 k) 8 a) : NodeByte c a := by
  obtain ⟨i,h,rfl⟩ := ha
  exact ⟨k+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem header (e : Entry c s) : 1344 ≤ c.extent := by
  have h := e.layout.offsetAfterHeader
  have f := e.layout.tableFits
  unfold PeerAt.stateHeaderSize at h
  omega

theorem flagSpan (e : Entry c s) {v : Peer} (peer : v.toNat < c.count)
    (ha : Span (c.flags v) 8 a) : NodeByte c a := by
  have fit := PeerAt.recordFits e.layout peer
  have ext : (v.setWidth 64).toNat = v.toNat := by simp; have := v.isLt; omega
  have loc : c.flags v = c.node + BitVec.ofNat 64
      (PeerAt.slotOffset c.start.toNat v.toNat + 72) := by
    rw [Context.flags,BitVec.ofNat_add,← ext,← PeerAt.scalarOffset]
    simp only [BitVec.add_assoc]
    rfl
  rw [loc] at ha
  apply nodeField _ ha
  unfold PeerAt.peerStride at fit
  omega


theorem localByte {k : Nat} (hk : k < 14) (ha : Span (c.slot k) 8 a) : Span c.stack 112 a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨8*k+i,by omega,by rw [Context.slot,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem stackSpan (h : Span c.stack 112 a) : StackByte c a := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by omega,rfl⟩

theorem canonicalPC (e : Entry c s) {k : Nat} (hk : k < 280) :
    canonical (c.base + BitVec.ofNat 64 k) = true :=
  e.canonicalCode _ (.inl ⟨k,hk,rfl⟩)

theorem slotSeparate {i j : Nat} (hi : i < 15) (hj : j < 15) (ne : i ≠ j)
    (ha : Span (c.slot i) 8 a) : ¬ Span (c.slot j) 8 a := by
  obtain ⟨k,hk,rfl⟩ := ha
  rintro ⟨l,hl,eq⟩
  exact stackApart (c:=c) hi hj ne ⟨k,hk⟩ ⟨l,hl⟩ eq

theorem readPeer (m : Mem) (p : Val) (v : Peer) :
    (m.writeSize .d p (v.setWidth 64)).readSize .d p = v.setWidth 64 := by
  change (m.writeN p (v.setWidth 64) 4).readN p 4 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readN_bytes _ 4 p (v.setWidth 64) (fun k hk => writeN_in m 4 p _ k hk (by decide)) i]
  by_cases small : i < 32
  · simp [small]
  · simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge v i (by omega),small]

end Libp2p.KeepOutbound.X86_64
