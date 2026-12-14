import Proofs.FanoutClearTopicX86_64Invoke

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem frameBytes {base : Val} {s : Cpu} (e : Entry base s) :
    (frame s).toNat = s.regs.rsp.toNat - 64 :=
  BitVec.toNat_sub_of_le (show 64#64 ≤ s.regs.rsp from e.stackExtent.1)

private theorem slotBytes {base : Val} {s : Cpu} (e : Entry base s) (k : Nat) (fit : k < 9) :
    (slot s k).toNat = s.regs.rsp.toNat - 64 + 8*k := by
  unfold slot address
  have extent := e.stackExtent
  rw [BitVec.toNat_add, frameBytes e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (by omega : 8*k < 2^64), Nat.mod_eq_of_lt (by omega : s.regs.rsp.toNat - 64 + 8*k < 2^64)]

theorem apartSlots {s : Cpu} (l r : Nat) (left : l < 9) (right : r < 9) (different : l ≠ r) :
    Disjoint (slot s l) 8 (slot s r) 8 := by
  rcases Nat.lt_or_gt_of_ne different with less | greater
  · exact distinctOffsets (show 8*l+8 ≤ 8*r by omega) (show 8*r+8 ≤ 2^64 by omega)
  · intro a first second
    exact distinctOffsets (show 8*r+8 ≤ 8*l by omega) (show 8*l+8 ≤ 2^64 by omega) a second first

private theorem slotCanon {base : Val} {s : Cpu} (e : Entry base s) (k i width : Nat)
    (fits : 8*k+width ≤ 72) (small : i < width) :
    canonical (slot s k + BitVec.ofNat 64 i) = true := by
  unfold slot address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact e.stackCanonical ⟨8*k+i, by omega⟩

private theorem callFrame {base : Val} {s t : Cpu} {n : Nat} {a : Val} {len : Nat}
    (outside : Disjoint a len (frame s) 72) :
    Agree (leafEntry base s t n).mem t.mem a len := by
  have other (k : Nat) (small : k < 9) : Disjoint a len (slot s k) 8 :=
    fun p accessible stk => outside p accessible (slotFrame s small stk)
  exact (((show Agree t.mem t.mem a len from fun _ _ => rfl).writeWord (other 1 (by decide))).writeWord
    (other 2 (by decide))).writeWord (other 0 (by decide))

private theorem callHeader {base : Val} {s t : Cpu} {n o : Nat}
    (e : Entry base s) (h : Header base s t n) (fit : o + 8 ≤ 2008) :
    (leafEntry base s t n).mem.readSize .q (address (input s).state o) =
      s.mem.readSize .q (address (input s).state o) := by
  have same : Agree (leafEntry base s t n).mem t.mem (input s).state (input s).bytes :=
    callFrame (fun a node stk => e.frameState a stk node)
  exact (Agree.readWord (Agree.subspan same (Nat.le_trans fit (stateHeaderFits e.geometry)))).trans
    (headerWord e h fit)

private theorem callIndex {base : Val} {s t : Cpu} {n : Nat} :
    (leafEntry base s t n).mem.readSize .q (slot s 1) = BitVec.ofNat 64 n := by
  change (((t.mem.writeSize .q (slot s 1) _).writeSize .q (slot s 2) _).writeSize .q
    (slot s 0) _).readSize .q (slot s 1) = _
  rw [readWord_disjoint _ _ _ _ (apartSlots 1 0 (by decide) (by decide) (by decide)),
    readWord_disjoint _ _ _ _ (apartSlots 1 2 (by decide) (by decide) (by decide))]
  exact readSize_writeSize_q _ _ _

private theorem callIndexTopic {base : Val} {s t : Cpu} {n : Nat} :
    (leafEntry base s t n).mem.readSize .q (slot s 2) = BitVec.ofNat 64 (input s).topic := by
  change (((t.mem.writeSize .q (slot s 1) _).writeSize .q (slot s 2) _).writeSize .q
    (slot s 0) _).readSize .q (slot s 2) = _
  rw [readWord_disjoint _ _ _ _ (apartSlots 2 0 (by decide) (by decide) (by decide))]
  exact readSize_writeSize_q _ _ _

theorem callLink {base : Val} {s t : Cpu} {n : Nat} :
    (leafEntry base s t n).mem.readSize .q (slot s 0) = resume base :=
  readSize_writeSize_q _ _ _

theorem destination (offset : Nat) (base : Val) : base + BitVec.ofNat 64 offset = address base offset := rfl

private theorem imageAtLeaf {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) : PeerTopicAt.X86_64.ImageLoaded (leaf base) (leafEntry base s t n).mem := by
  have stack : Disjoint (leaf base) 32 (frame s) 72 := fun a text stk => e.frameLeaf a stk text
  have state : Disjoint (leaf base) 32 (input s).state (input s).bytes := fun a text node => e.stateLeaf a node text
  have same : Agree (leafEntry base s t n).mem s.mem (leaf base) 32 := by
    apply Agree.trans (callFrame (base := base) (t := t) (n := n) stack)
    exact Agree.trans (fun a _ => h.memory a) (Agree.trans (activeFrame base s n stack)
      (Agree.trans (updatesFrame e.geometry _ h.bound state) (savedFrame s stack)))
  unfold PeerTopicAt.X86_64.ImageLoaded PeerTopicAt.X86_64.memoryImage
  rw [← e.leafImage]
  apply List.map_congr_left
  intro i inside
  rw [same _ ⟨i,List.mem_range.mp inside,rfl⟩]

private theorem callValues {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    let u := leafEntry base s t n
    PeerTopicAt.X86_64.stateSize u = (input s).bytes ∧
    (PeerTopicAt.X86_64.tableStart u).toNat = (input s).peerTopicTable ∧
    PeerTopicAt.X86_64.peerCount u = (input s).peers ∧
    (PeerTopicAt.X86_64.topicCount u).toNat = (input s).topics ∧
    (PeerTopicAt.X86_64.peerIndex u).toNat = n ∧
    (PeerTopicAt.X86_64.topicIndex u).toNat = (input s).topic := by
  have nFits : n < 2^64 := by
    have := h.bound
    have := e.geometry.peerTopicLayout.peersBound
    unfold PeerTopicAt.maxPeers at *
    omega
  have topicFits : (input s).topic < 2^64 := by unfold Input.topic; exact BitVec.isLt _
  constructor
  · have word := callHeader (o := 0) e h (by decide)
    simp only [address, BitVec.add_zero] at word
    exact congrArg BitVec.toNat word
  refine ⟨congrArg BitVec.toNat (callHeader (o := PeerTopicAt.peerTopicOffsetField) e h (by decide)),
    congrArg BitVec.toNat (callHeader (o := peerCountField) e h (by decide)),
    congrArg BitVec.toNat (callHeader (o := PeerTopicAt.topicCountField) e h (by decide)), ?_, ?_⟩
  · change ((leafEntry base s t n).mem.readSize .q (slot s 1)).toNat = n
    rw [callIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
  · change ((leafEntry base s t n).mem.readSize .q (slot s 1 + 8#64)).toNat = _
    rw [slotNext s 1, callIndexTopic, BitVec.toNat_ofNat, Nat.mod_eq_of_lt topicFits]

theorem leafContract {base : Val} {s t : Cpu} {n : Nat}
    (e : Entry base s) (h : Header base s t n) (valid : n < (input s).peers) :
    PeerTopicAt.X86_64.Entry (leaf base) (leafEntry base s t n) := by
  let u := leafEntry base s t n
  obtain ⟨state, table, peers, topics, ix, tx⟩ := callValues e h
  have align (k : Nat) (fit : k < 9) : (slot s k).toNat % 8 = 0 := by
    rw [slotBytes e k fit]
    have := e.stackAligned
    have := e.stackExtent.1
    omega
  have ext (k : Nat) (fit : k < 9) (m : Nat) (safe : 8*k+m ≤ 72) :
      (slot s k).toNat + m ≤ 2^64 := by
    rw [slotBytes e k fit]
    have := e.stackExtent
    omega
  have layout : PeerTopicAt.Layout (PeerTopicAt.X86_64.stateSize u)
      (PeerTopicAt.X86_64.tableStart u).toNat (PeerTopicAt.X86_64.peerCount u)
      (PeerTopicAt.X86_64.topicCount u).toNat := by
    rw [state,table,peers,topics]
    exact e.geometry.peerTopicLayout
  refine ⟨imageAtLeaf e h, h.running, rfl, layout, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ix, peers]; exact valid
  · rw [tx, topics]; exact e.geometry.topicValid
  · rw [state]; exact e.geometry.stateSpan
  · intro i fit
    rw [state] at fit
    exact e.stateCanonical i fit
  · exact ext 1 (by decide) 16 (by decide)
  · exact ext 3 (by decide) 8 (by decide)
  · exact ⟨e.geometry.stateAligned, align 1 (by decide), align 3 (by decide)⟩
  · intro i
    change canonical (address (input s).state PeerTopicAt.topicCountField + BitVec.ofNat 64 i.val) = true
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply e.stateCanonical
    have hs := stateHeaderFits e.geometry
    have ib := i.isLt
    unfold PeerTopicAt.topicCountField
    omega
  · intro i
    change canonical (address (input s).state PeerTopicAt.peerTopicOffsetField + BitVec.ofNat 64 i.val) = true
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply e.stateCanonical
    have hs := stateHeaderFits e.geometry
    have ib := i.isLt
    unfold PeerTopicAt.peerTopicOffsetField
    omega
  · intro i; exact slotCanon e 1 i.val 16 (by decide) i.isLt
  · intro i; exact slotCanon e 3 i.val 8 (by decide) i.isLt
  · intro i; exact slotCanon e 0 i.val 8 (by decide) i.isLt
  · change (slot s 0).toNat % 16 = 8
    rw [slotBytes e 0 (by decide)]
    have := e.stackAligned
    have := e.stackExtent.1
    omega
  · intro a output conflict
    have out : Span (slot s 3) 8 a := by
      obtain ⟨i, hit⟩ := output
      exact ⟨i.val,i.isLt,hit⟩
    rcases conflict with ⟨i, fit, hit⟩ | inputWords
    · rw [state] at fit
      exact e.frameState a (slotFrame s (by decide) out) ⟨i,fit,hit⟩
    · rcases inputWords with ⟨i, hit⟩ | ⟨i, hit⟩
      · exact apartSlots 3 1 (by decide) (by decide) (by decide) a out ⟨i.val,i.isLt,hit⟩
      · change a = slot s 1 + 8#64 + _ at hit
        rw [slotNext s 1] at hit
        exact apartSlots 3 2 (by decide) (by decide) (by decide) a out ⟨i.val,i.isLt,hit⟩
  · intro i j hit
    exact apartSlots 3 0 (by decide) (by decide) (by decide) _ ⟨i.val,i.isLt,rfl⟩ ⟨j.val,j.isLt,hit⟩
  · intro i j hit
    exact e.frameLeaf _ (slotFrame s (i := 3) (by decide) ⟨i.val,i.isLt,rfl⟩)
      ⟨j.val,j.isLt,hit⟩
  · change canonical (u.mem.readSize .q (slot s 0)) = true
    rw [callLink]
    exact e.wrapperCanonical 60
  · intro off site hit
    change u.mem.readSize .q (slot s 0) = _ at hit
    rw [callLink] at hit
    have inside : off < 32 := by simp [PeerTopicAt.X86_64.offsets] at site; omega
    exact e.wrapperLeaf (resume base) ⟨60,by decide,rfl⟩ ⟨off,inside,hit⟩

theorem invokeLeaf {base : Val} {s t : Cpu} {n : Nat}
    (e : Entry base s) (h : Header base s t n) (valid : n < (input s).peers) :
    ∃ out, Retires base (nestedTrace base s) (leafEntry base s t n) out ∧
      out.rip = resume base ∧ out.regs.rsp = slot s 1 ∧ out.ms = none ∧
      out.mem = scratch base s t.mem n ∧
      (∀ r : GPR, r ∉ ([.rax,.rsp] : List GPR) → out.regs.get r = (leafEntry base s t n).regs.get r) ∧
      VarintLength.X86_64.ambient out = VarintLength.X86_64.ambient (leafEntry base s t n) ∧
      out.oracle.bits = (leafEntry base s t n).oracle.bits := by
  let u := leafEntry base s t n
  obtain ⟨out, run, pc, sp, live, mem, regs, amb, oracle⟩ := callLeaf (leafContract e h valid)
  obtain ⟨_, table, _, topics, ix, tx⟩ := callValues e h
  have result : PeerTopicAt.X86_64.resultOffset u = BitVec.ofNat 64 ((input s).flagsOffset n) := by
    unfold PeerTopicAt.X86_64.resultOffset Input.flagsOffset
    rw [table, topics, ix, tx]
  change out.rip = u.mem.readSize .q (slot s 0) at pc
  rw [callLink] at pc
  change out.regs.rsp = slot s 0 + 8#64 at sp
  rw [slotNext s 0] at sp
  refine ⟨out, run, pc, sp, live, ?_, regs, amb, oracle⟩
  rw [mem]
  change (leafEntry base s t n).mem.writeSize .q (slot s 3) (PeerTopicAt.X86_64.resultOffset u) = _
  rw [result]
  rfl

end Libp2p.FanoutClearTopic.X86_64
