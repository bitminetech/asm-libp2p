import Proofs.GossipInReadyARM64Memory

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

private theorem savedState {base : Addr} {s : State} (_e : Entry base s) :
    (streamReady base s).mem = frameMemory s 4 :=
  (frame_stage s).1.symm

private theorem headerBound {base : Addr} {s : State} (e : Entry base s) :
    1328 ≤ (input s).bytes := by
  have start := e.layout.streams.offsetAfterHeader
  have fits := e.layout.streams.tableFits
  change 2008 ≤ (input s).streamTable.toNat at start
  omega

private theorem streamFacts {base : Addr} {s : State} (e : Entry base s) :
    StreamIndex.ARM64.stateSize (streamReady base s) = (input s).bytes ∧
    StreamIndex.ARM64.tableStart (streamReady base s) = (input s).streamTable ∧
    StreamIndex.ARM64.tableCount (streamReady base s) = (input s).streamCount ∧
    StreamIndex.ARM64.inputOffset (streamReady base s) = (input s).streamOffset := by
  let u := streamReady base s
  have mem : u.mem = frameMemory s 4 := savedState e
  have stateReg : u.readReg64 .x0 = stateAddr s := rfl
  have queryReg : u.readReg64 x1 = queryAddr s := rfl
  have grant := frame_agree s 4 e.stateFrame
  have bound (off : Nat) (h : off + 8 ≤ 1328) : off + 8 ≤ (input s).bytes :=
    Nat.le_trans h (headerBound e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold StreamIndex.ARM64.stateSize
    rw [stateReg, mem]
    have same := (grant.subspan (offset := 0) (size := 8) (bound 0 (by decide))).read64
    change (frameMemory s 4).read64 (stateAddr s + 0#64) = s.mem.read64 (stateAddr s + 0#64) at same
    rw [BitVec.add_zero] at same
    exact congrArg BitVec.toNat same
  · unfold StreamIndex.ARM64.tableStart StreamIndex.ARM64.tableField
    rw [stateReg, mem]
    exact (grant.subspan (offset := StreamIndex.streamOffsetField) (size := 8)
      (bound _ (by decide))).read64
  · unfold StreamIndex.ARM64.tableCount StreamIndex.ARM64.tableField
    rw [stateReg, mem, BitVec.add_assoc]
    exact congrArg BitVec.toNat ((grant.subspan (offset := 1320) (size := 8)
      (bound 1320 (by decide))).read64)
  · unfold StreamIndex.ARM64.inputOffset
    rw [queryReg, mem]
    exact (frame_agree s 4 e.queryFrame).read64

theorem streamBoundary {base : Addr} {s : State} (e : Entry base s) :
    StreamIndex.ARM64.Entry (streamEntry base) (streamReady base s) := by
  obtain ⟨size, start, count, offset⟩ := streamFacts e
  refine
    { loaded := ?_
      running := (prefix_status base s 5).trans e.running
      pc := rfl
      layout := by rw [size, start, count]; exact e.layout.streams
      offsetValid := by rw [start, count, offset]; exact e.layout.stream
      stateSpan := by rw [size]; exact e.layout.stateSpan
      stateReadable := ?_
      indexSpan := e.layout.querySpan
      outputSpan := slotExtent e 4
      tableReadable := ?_
      indexReadable := ?_
      outputWritable := ?_
      aligned := ⟨e.layout.stateAligned, e.layout.queryAligned, slotAlignment e 4⟩
      separate := ?_
      codeSeparate := ?_
      returnOutside := ?_
      stackAligned := (MplexHeader.ARM64.sp_alignment _).mp
        (prefix_align base s 5 (by decide) e.stackExtent e.stackAligned) }
  · rw [savedState e]
    intro i
    obtain ⟨a, p, word⟩ := e.streamImage i
    have apart : Disjoint (streamEntry base) 44 (frame s) 64 := fun x c f => e.frameStream x f c
    have agree := (frame_agree s 4 apart).subspan (offset := 4 * i.val) (size := 4)
      (by have h : i.val < 11 := i.isLt; omega)
    exact ⟨a, agree.canExec.trans p, agree.read32.trans word⟩
  · intro i h
    rw [size] at h
    change (streamReady base s).mem.canRead (address (stateAddr s) i) 1 = true
    rw [savedState e]
    exact frame_canRead s 4 _ 1 (e.stateReadable i 1 (by omega))
  · change (streamReady base s).mem.canRead (address (stateAddr s) 1312) 8 = true
    rw [savedState e]
    exact frame_canRead s 4 _ 8 (e.stateReadable 1312 8 (by have := headerBound e; omega))
  · change (streamReady base s).mem.canRead (queryAddr s) 8 = true
    rw [savedState e]
    exact frame_canRead s 4 _ 8 e.queryReadable
  · change (streamReady base s).mem.canWrite (slot s 4) 8 = true
    rw [savedState e, frame_canWrite]
    exact e.stackWritable 4
  · intro a inOutput overlaps
    obtain ⟨i, hi⟩ := inOutput
    have inFrame : Span (frame s) 64 a := slotInFrame s 4 ⟨i.val, i.isLt, hi⟩
    rcases overlaps with ⟨i, h, atState⟩ | ⟨i, atQuery⟩
    · rw [size] at h
      exact e.stateFrame a ⟨i, h, atState⟩ inFrame
    · exact e.queryFrame a ⟨i.val, i.isLt, atQuery⟩ inFrame
  · intro i j same
    exact e.frameStream _ (slotInFrame s 4 ⟨i.val, i.isLt, rfl⟩) ⟨j.val, j.isLt, same⟩
  · intro i same
    change base + 20#64 = base - 23760#64 + BitVec.ofNat 64 (4 * i.val) at same
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
    have cancel := (BitVec.add_right_inj base).mp same
    have moved := congrArg (fun a => 23760#64 + a) cancel
    change 23760#64 + 20#64 = 23760#64 + (-23760#64 + BitVec.ofNat 64 (4 * i.val)) at moved
    rw [← BitVec.add_assoc, show 23760#64 + (-23760#64) = 0#64 from rfl, BitVec.zero_add] at moved
    have n := congrArg BitVec.toNat moved
    change 23780 = (BitVec.ofNat 64 (4 * i.val)).toNat at n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have h : i.val < 11 := i.isLt; omega)] at n
    have := i.isLt
    omega

theorem returnsStream {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Retires base (streamTrace base s) (streamReady base s) t ∧
      t.pc = streamResume base ∧ t.sp = frame s ∧ t.status = s.status ∧
      t.mem = streamMemory s ∧ t.trace = s.trace ∧
      ambient t = ambient (s.writeReg64 .sp (frame s)) ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        t.readReg64 (.gpr i) = (streamReady base s).readReg64 (.gpr i)) := by
  obtain ⟨t, run, pc, sp, live, _, mem, trace, amb, regs⟩ := call_stream (streamBoundary e)
  obtain ⟨_, start, _, offset⟩ := streamFacts e
  have value : StreamIndex.ARM64.resultIndex (streamReady base s) = (input s).streamIndex := by
    unfold StreamIndex.ARM64.resultIndex
    rw [start, offset]
    rfl
  refine ⟨t, run, pc, sp, live.trans (prefix_status base s 5), ?_, trace, amb, regs⟩
  rw [mem, StreamIndex.ARM64.referenceMemory, value]
  rfl

end Libp2p.GossipInReady.ARM64
