import Proofs.PeerFindARM64Changes

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def inputState (base : Address) (s : State) :=
  compareEntry base (segment s argumentsSites)

structure LoopKept (s t : State) : Prop extends Preserved s t where
  slot : t.readReg64 cursor = s.readReg64 cursor
  count : t.readReg64 remaining = s.readReg64 remaining

theorem LoopKept.trans {s t u : State} (a : LoopKept s t) (b : LoopKept t u) :
    LoopKept s u :=
  ⟨a.toPreserved.trans b.toPreserved, b.slot.trans a.slot, b.count.trans a.count⟩

def setupEvents (base slot sp : Address) : List Event :=
  argumentEvents base slot sp ++ [(site base 31, [])]

private theorem close_setup {base : Address} {s t : State}
    (pc : s.pc = site base 17) (live : s.status = .Running)
    (c : CodeGrant base s.sp s.mem)
    (run : Run base (argumentEvents base (s.readReg64 cursor) s.sp) s t)
    (kept : Preserved s t) (atEnd : t.pc = s.pc + 56#64)
    (mem : t.mem = argumentsMemory s)
    (cur : t.readReg64 cursor = s.readReg64 cursor)
    (count : t.readReg64 remaining = s.readReg64 remaining) :
    Run base (setupEvents base (s.readReg64 cursor) s.sp) s (compareEntry base t) ∧
    LoopKept s (compareEntry base t) := by
  have endPC : t.pc = site base 31 := by
    rw [show t.pc = _ from atEnd,pc]
    change base + 68#64 + 56#64 = base + 124#64
    rw [BitVec.add_assoc]; rfl
  have image : HasImage base t.mem := by
    rw [show t.mem = _ from mem]
    exact ((arguments_changes s).toFrameChanges.code c).self
  refine ⟨run.append (branch_to_comparator endPC (kept.status.trans live) image), ?_⟩
  exact ⟨⟨kept.status,kept.sp,
    (compare_read base t 19 (by decide)).trans kept.queryPtr,
    (compare_read base t 20 (by decide)).trans kept.length,
    (compare_read base t 23 (by decide)).trans kept.outputPtr,
    (compare_read base t 24 (by decide)).trans kept.statePtr,
    (compare_read base t 29 (by decide)).trans kept.fp⟩,
    (compare_read base t 21 (by decide)).trans cur,
    (compare_read base t 22 (by decide)).trans count⟩

theorem before_call {base : Address} (s : State)
    (pc : s.pc = site base 17) (live : s.status = .Running)
    (st : StackGrant s.sp s.mem) (c : CodeGrant base s.sp s.mem)
    (read : s.mem.canRead (s.readReg64 cursor + 16#64) 8 = true) :
    Run base (setupEvents base (s.readReg64 cursor) s.sp) s (inputState base s) ∧
    LoopKept s (inputState base s) := by
  obtain ⟨ready,events,kept⟩ := setup_ready s pc live c.self
    ((MplexHeader.ARM64.sp_alignment _).mpr st.aligned)
    read (fun i _ h => st.writes i h) (upper_away c.wrapperAway)
  have run := run_segment ready
  rw [events] at run
  obtain ⟨atEnd,mem,_,_,_,_,_,_,cur,count,_⟩ := arguments_effect s
  exact close_setup pc live c run kept atEnd mem cur count

theorem input_facts {base : Address} (s : State) (live : s.status = .Running)
    (kept : LoopKept s (inputState base s)) :
    let t := inputState base s
    Prepared base (s.readReg64 cursor + 24#64) (s.readReg64 query) t ∧
    Changes s.sp s.mem t.mem ∧
    ByteEquality.ARM64.descriptor t =
      ⟨48#64,0#64,48#64,0#64,s.mem.read64 (s.readReg64 cursor + 16#64)⟩ ∧
    ByteComparison.ARM64.rightLength t = s.readReg64 queryLength := by
  obtain ⟨mem,job,a,b,out⟩ := ready_arguments base s
  obtain ⟨desc,len⟩ := arguments_descriptor s
  obtain ⟨d,r⟩ := compare_descriptor base (segment s argumentsSites)
  have ds := d.trans desc
  have link : (inputState base s).readReg64 .lr = resume base := by
    simp [inputState, compareEntry, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  dsimp only
  refine ⟨⟨rfl,kept.status.trans live,link,?_,a,b,?_,?_,?_⟩,?_,ds,r.trans len⟩
  · rw [kept.sp]; exact job
  · rw [kept.sp]; exact out
  · exact congrArg ByteEquality.ARM64.Descriptor.leftExtent ds
  · exact congrArg ByteEquality.ARM64.Descriptor.rightExtent ds
  · unfold inputState; rw [mem]; exact arguments_changes s

theorem after_call {base left right : Address} {s : State}
    (p : Prepared base left right s) (entry : ByteComparison.ARM64.Entry (compareAt base) s)
    {same : Bool} (value : ByteComparison.ARM64.outcome s = some same) :
    ∃ t, Run base (ByteComparison.ARM64.invocationEvents (compareAt base) s) s t ∧
      t.pc = site base 32 ∧ LoopKept s t ∧ Changes s.sp s.mem t.mem ∧
      t.mem.read64 (s.sp + 144#64) = ByteEquality.ARM64.resultValue same := by
  obtain ⟨t,run,pc,live,sp,fp,stable,_,mem,word⟩ := run_comparator entry p.link value
  refine ⟨t,run,pc,⟨⟨live,sp,stable.2 19 (by decide),stable.2 20 (by decide),
    stable.2 23 (by decide),stable.2 24 (by decide),fp⟩,
    stable.2 21 (by decide),stable.2 22 (by decide)⟩,?_,?_⟩
  · have out : s.readReg64 output = _ := p.out
    rw [mem, out]
    exact (nested_changes s).scratch 144 _ (by decide) (by decide)
  · rw [← p.out]; exact word

#print axioms before_call
#print axioms input_facts
#print axioms after_call
end Libp2p.PeerFind.ARM64
