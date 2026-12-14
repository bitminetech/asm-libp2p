import Proofs.MsIsARM64Memory

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event)
open VarintLength.ARM64 (compareFlags)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev x9 : Reg := .gpr 9

theorem wrapperStep {base : Address} {s t : State} {e : Event} (i : Site)
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base i)
    (permits : granted s instructions[i.val]!) (result : (program base).evalInst instructions[i.val]! s = t)
    (trace : observed s instructions[i.val]! = e) : LocalStep base s t e := by
  subst t e
  apply LocalStep.fetched i live pc _ permits
  rw [pc]
  rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
  exact fetch_instruction image i

-- State between the six entry instructions. Each memory transition uses
-- the frame and result addresses from the unmodified ABI state.
def framed (s : State) := ((s.setMem (written s 2)).writeReg64 .sp (frameEnd s))

def front (base : Address) (s : State) (i : Nat) : State :=
  let a := framed s
  let b := a.writeReg64 .x29 (frameEnd s)
  let c := b.writeReg64 x9 (count s)
  let d := c.setMem (written s 3)
  match i with
  | 0 => s
  | 1 => a.setPC (base + 4)
  | 2 => b.setPC (base + 8)
  | 3 => c.setPC (base + 12)
  | 4 => d.setPC (base + 16)
  | _ => (d.setPState (compareFlags (count s) 128)).setPC (base + 20)

private theorem advanceBy (s : State) (base : Address) (offset : Address) :
    (s.setPC (base + offset)).advancePC = s.setPC (base + (offset + 4)) := by
  change s.setPC (base + offset + 4) = _
  rw [BitVec.add_assoc]

private theorem front0 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 0) (front base s 1) (wrapperObserve base s 0) := by
  change LocalStep base s (front base s 1) _
  have aligned := stackAligned e
  have first := e.stackWritable 2
  have second := e.stackWritable 3
  have a : stackWord s 2 = frameEnd s := (stackAt s 2 (by decide)).trans (BitVec.add_zero _)
  have b : stackWord s 3 = frameEnd s + 8 := stackAt s 3 (by decide)
  change s.mem.canWrite (stackWord s 2) 8 = true at first
  change s.mem.canWrite (stackWord s 3) 8 = true at second
  rw [a] at first
  rw [b] at second
  refine wrapperStep 0 e.wrapper e.live (e.pc.trans (BitVec.add_zero _).symm) ?_ ?_ ?_
  · change granted s instructions[0]!
    simp only [instructions, granted, observed, evalAddrMode, State.readReg64, AddrMode.baseReg]
    refine ⟨?_, fun _ => aligned⟩
    intro item mem
    have first' : s.mem.canWrite (s.sp + (-64#64)) 8 = true := by
      simpa [frameEnd, BitVec.sub_eq_add_neg] using first
    have second' : s.mem.canWrite (s.sp + (-64#64) + 8) 8 = true := by
      simpa [frameEnd, BitVec.sub_eq_add_neg] using second
    change item ∈ [⟨s.sp + (-64#64), 8, true⟩, ⟨s.sp + (-64#64) + 8, 8, true⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact first'
    · exact second'
  · change (program base).evalInst instructions[0]! s = _
    rw [spill base s aligned first second]
    simp only [front, framed, written, writes, writeOne, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, a, b, State.advancePC, State.setPC, State.writeReg64,
      State.setMem, e.pc]
    rfl
  · change observed s instructions[0]! = _
    simp [observed, instructions, evalAddrMode, State.readReg64, wrapperObserve, a, b, frameEnd,
      BitVec.sub_eq_add_neg, e.pc, pcAt]

def nextPC (base : Address) (s : State) : Address :=
  if maximumComparedBytes < (count s).toNat then resume base else pcAt base 6

private theorem front1 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 1) (front base s 2) (wrapperObserve base s 1) := by
  refine wrapperStep 1 (writtenWrapper e 2) e.live rfl ⟨(fun _ h => nomatch h), trivial⟩ ?_ rfl
  change (program base).evalInst instructions[1]! (front base s 1) = _
  rw [setFrame]
  exact advanceBy ((framed s).writeReg64 .x29 (frameEnd s)) base 4

private theorem front2 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 2) (front base s 3) (wrapperObserve base s 2) := by
  have grant := writtenReadable s 2 (length s) 8 e.lengthReadable
  have caught : observed (front base s 2) instructions[2]! = wrapperObserve base s 2 := by
    simp [observed, instructions, evalAddrMode, wrapperObserve, pcAt, length, front, framed,
      State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write]
  refine wrapperStep 2 (writtenWrapper e 2) e.live rfl ?_ ?_ caught
  · refine ⟨?_, fun contradiction => nomatch contradiction⟩
    intro a mem
    change a ∈ (observed (front base s 2) instructions[2]!).2 at mem
    rw [caught] at mem
    change a ∈ [⟨length s, 8, false⟩] at mem
    rcases List.mem_singleton.mp mem with rfl
    exact grant
  · change (program base).evalInst instructions[2]! (front base s 2) = _
    rw [loadLength _ _ grant]
    have unchanged := lengthUnchanged e 2
    change ((front base s 2).writeReg64 x9 ((written s 2).read64 (length s))).advancePC = _
    rw [unchanged]
    exact advanceBy (((framed s).writeReg64 .x29 (frameEnd s)).writeReg64 x9 (count s)) base 8

private theorem front3 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 3) (front base s 4) (wrapperObserve base s 3) := by
  have grant := (writtenWritable s 2 (output s) 8).trans e.resultWritable
  have caught : observed (front base s 3) instructions[3]! = wrapperObserve base s 3 := by
    simp [observed, instructions, evalAddrMode, wrapperObserve, pcAt, output, front, framed,
      State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write]
    rfl
  refine wrapperStep 3 (writtenWrapper e 2) e.live rfl ?_ ?_ caught
  · refine ⟨?_, fun contradiction => nomatch contradiction⟩
    intro a mem
    change a ∈ (observed (front base s 3) instructions[3]!).2 at mem
    rw [caught] at mem
    change a ∈ [⟨output s, 8, true⟩] at mem
    rcases List.mem_singleton.mp mem with rfl
    exact grant
  · change (program base).evalInst instructions[3]! (front base s 3) = _
    rw [clearOutput _ _ grant]
    exact advanceBy ((((framed s).writeReg64 .x29 (frameEnd s)).writeReg64 x9 (count s)).setMem
      (written s 3)) base 12

private theorem front4 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 4) (front base s 5) (wrapperObserve base s 4) := by
  refine wrapperStep 4 (writtenWrapper e 3) e.live rfl ⟨(fun _ h => nomatch h), trivial⟩ ?_ rfl
  change (program base).evalInst instructions[4]! (front base s 4) = _
  rw [compareLength]
  have exactRead : (front base s 4).readReg64 x9 = count s := by
    simp [front, State.setPC, State.readReg64, State.writeReg64, State.setMem, RegFile.read, RegFile.write]
  rw [exactRead]
  exact advanceBy ((front base s 4).setPState (compareFlags (count s) 128)) base 16

private theorem front5 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (front base s 5) ((front base s 5).setPC (nextPC base s))
      (wrapperObserve base s 5) := by
  refine wrapperStep 5 (writtenWrapper e 3) e.live rfl ⟨(fun _ h => nomatch h), trivial⟩ ?_ rfl
  change (program base).evalInst instructions[5]! (front base s 5) = _
  rw [branchLength base _ (count s) rfl]
  unfold nextPC
  split
  · change (front base s 5).setPC (base + 20 + 48) = (front base s 5).setPC (base + 68)
    exact congrArg (front base s 5).setPC (show base + 20#64 + 48 = base + 68#64 by rw [BitVec.add_assoc]; rfl)
  · change (front base s 5).setPC (base + 20 + 4) = (front base s 5).setPC (base + 24)
    exact congrArg (front base s 5).setPC (show base + 20#64 + 4 = base + 24#64 by rw [BitVec.add_assoc]; rfl)

theorem prefixRun {base : Address} {s : State} (e : Entry base s) :
    LocalRun base s (([0, 1, 2, 3, 4, 5] : List Site).map (wrapperObserve base s))
      ((front base s 5).setPC (nextPC base s)) := by
  exact .next (front0 e) (.next (front1 e) (.next (front2 e)
    (.next (front3 e) (.next (front4 e) (.next (front5 e) (.done _))))))

end Libp2p.MsIs.ARM64
