import Proofs.GossipInReadyARM64Between

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 3500000
set_option maxRecDepth 8000


private theorem headerBound {base : Addr} {s : State} (e : Entry base s) :
    1344 ≤ (input s).bytes := by
  have start := e.layout.peers.offsetAfterHeader
  have fits := e.layout.peers.tableFits
  change 2008 ≤ (input s).peerTable.toNat at start
  omega

private theorem peerFacts {base : Addr} {s t : State} (e : Entry base s) :
    PeerAt.ARM64.stateSize (peerReady base s t) = (input s).bytes ∧
    PeerAt.ARM64.tableStart (peerReady base s t) = (input s).peerTable ∧
    PeerAt.ARM64.tableCount (peerReady base s t) = (input s).peerCount ∧
    PeerAt.ARM64.indexValue (peerReady base s t) = (input s).peerIndex := by
  let u := peerReady base s t
  have mem : u.mem = frameMemory s 6 := (frame_stage s).2.2.1.symm
  have stateReg : u.readReg64 .x0 = stateAddr s := rfl
  have queryReg : u.readReg64 x1 = slot s 5 := rfl
  have grant := frame_agree s 6 e.stateFrame
  have bound (off : Nat) (h : off + 8 ≤ 1344) : off + 8 ≤ (input s).bytes :=
    Nat.le_trans h (headerBound e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PeerAt.ARM64.stateSize
    rw [stateReg, mem]
    have same := (grant.subspan (offset := 0) (size := 8) (bound 0 (by decide))).read64
    change (frameMemory s 6).read64 (stateAddr s + 0#64) = s.mem.read64 (stateAddr s + 0#64) at same
    rw [BitVec.add_zero] at same
    exact congrArg BitVec.toNat same
  · unfold PeerAt.ARM64.tableStart PeerAt.ARM64.tableField
    rw [stateReg, mem]
    exact (grant.subspan (offset := PeerAt.peerOffsetField) (size := 8)
      (bound _ (by decide))).read64
  · unfold PeerAt.ARM64.tableCount PeerAt.ARM64.tableField
    rw [stateReg, mem, BitVec.add_assoc]
    exact congrArg BitVec.toNat ((grant.subspan (offset := 1336) (size := 8)
      (bound 1336 (by decide))).read64)
  · unfold PeerAt.ARM64.indexValue
    rw [queryReg, mem]
    exact frame_read_word s 6 [0, 1, 2, 3, 4] [] 5 rfl (by decide)

theorem peerBoundary {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) : PeerAt.ARM64.Entry (peerEntry base) (peerReady base s t) := by
  let u := peerReady base s t
  have mem : u.mem = frameMemory s 6 := (frame_stage s).2.2.1.symm
  obtain ⟨size, start, count, index⟩ := peerFacts (t := t) e
  refine
    { loaded := ?_
      running := r.running.trans e.running
      pc := rfl
      layout := by rw [size, start, count]; exact e.layout.peers
      indexValid := by rw [index, count]; exact e.layout.peer
      stateSpan := by rw [size]; exact e.layout.stateSpan
      stateReadable := ?_
      indexSpan := slotExtent e 5
      outputSpan := slotExtent e 6
      tableReadable := ?_
      indexReadable := ?_
      outputWritable := ?_
      aligned := ⟨e.layout.stateAligned, slotAlignment e 5, slotAlignment e 6⟩
      separate := ?_
      codeSeparate := ?_
      returnOutside := ?_
      stackAligned := r.sp ▸ frameAligned e }
  · change PeerAt.ARM64.HasImage _ u.mem
    rw [mem]
    intro i
    obtain ⟨a, p, word⟩ := e.peerImage i
    have apart : Disjoint (peerEntry base) 28 (frame s) 64 := fun x c f => e.framePeer x f c
    have agree := (frame_agree s 6 apart).subspan (offset := 4 * i.val) (size := 4)
      (by have h : i.val < 7 := i.isLt; omega)
    exact ⟨a, agree.canExec.trans p, agree.read32.trans word⟩
  · intro i h
    rw [size] at h
    change u.mem.canRead (address (stateAddr s) i) 1 = true
    rw [mem]
    exact frame_canRead s 6 _ 1 (e.stateReadable i 1 (by omega))
  · change u.mem.canRead (address (stateAddr s) 1328) 8 = true
    rw [mem]
    exact frame_canRead s 6 _ 8 (e.stateReadable 1328 8 (by have := headerBound e; omega))
  · change u.mem.canRead (slot s 5) 8 = true
    rw [mem]
    exact frame_canRead s 6 _ 8 (e.stackReadable 5)
  · change u.mem.canWrite (slot s 6) 8 = true
    rw [mem, frame_canWrite]
    exact e.stackWritable 6
  · intro a inOutput overlaps
    obtain ⟨i, hi⟩ := inOutput
    have inSlot : Span (slot s 6) 8 a := ⟨i.val, i.isLt, hi⟩
    rcases overlaps with ⟨i, h, atState⟩ | ⟨i, atQuery⟩
    · rw [size] at h
      exact e.stateFrame a ⟨i, h, atState⟩ (slotInFrame s 6 inSlot)
    · exact slots_disjoint s 6 5 (by decide) a inSlot ⟨i.val, i.isLt, atQuery⟩
  · intro i j same
    exact e.framePeer _ (slotInFrame s 6 ⟨i.val, i.isLt, rfl⟩) ⟨j.val, j.isLt, same⟩
  · intro i same
    change base + 52#64 = base - 9808#64 + BitVec.ofNat 64 (4 * i.val) at same
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
    have cancel := (BitVec.add_right_inj base).mp same
    have moved := congrArg (fun a => 9808#64 + a) cancel
    change 9808#64 + 52#64 = 9808#64 + (-9808#64 + BitVec.ofNat 64 (4 * i.val)) at moved
    rw [← BitVec.add_assoc, show 9808#64 + (-9808#64) = 0#64 from rfl, BitVec.zero_add] at moved
    have n := congrArg BitVec.toNat moved
    change 9860 = (BitVec.ofNat 64 (4 * i.val)).toNat at n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have h : i.val < 7 := i.isLt; omega)] at n
    have := i.isLt
    omega

theorem returnsPeer {base : Addr} {s t : State} (e : Entry base s) (r : StreamReturned base s t) :
    ∃ v, Retires base (peerTrace base s) (peerReady base s t) v ∧
      v.pc = peerResume base ∧ v.sp = frame s ∧ v.status = s.status ∧
      v.mem = peerMemory s ∧ v.trace = t.trace ∧ ambient v = ambient t ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        v.readReg64 (.gpr i) = (peerReady base s t).readReg64 (.gpr i)) := by
  obtain ⟨v, run, pc, sp, live, _, mem, trace, amb, regs⟩ := call_peer (peerBoundary e r)
  obtain ⟨_, start, _, index⟩ := peerFacts (t := t) e
  have value : PeerAt.ARM64.resultOffset (peerReady base s t) = BitVec.ofNat 64 (input s).peerOffset := by
    unfold PeerAt.ARM64.resultOffset
    rw [start, index]
    rfl
  refine ⟨v, run, pc, sp.trans r.sp, live.trans r.running, ?_, trace, ?_, regs⟩
  · rw [mem, PeerAt.ARM64.referenceMemory, value]
    rfl
  · exact amb

end Libp2p.GossipInReady.ARM64
