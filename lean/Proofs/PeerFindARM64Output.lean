import Proofs.PeerFindARM64Restore
import Requirements.PeerFindARM64Boundary

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

def storeEvents (base out : Address) : List Event := [(site base 40,[⟨out,8,true⟩])]

theorem instruction_40 : instructions[40]! = .str .X64 .x0 (.Offset savedOutput 0) := rfl

theorem store_word (pc : u.pc = site base 40) (live : u.status = .Running)
    (image : HasImage base u.mem) (w : u.mem.canWrite (u.readReg64 savedOutput) 8 = true) :
    ∃ t, Run base (storeEvents base (u.readReg64 savedOutput)) u t ∧
       t.pc = site base 41 ∧ t.status = .Running ∧ t.sp = u.sp ∧
       t.mem = u.mem.write64 (u.readReg64 savedOutput) (u.readReg64 .x0) := by
  have grant : granted u instructions[40]! := by
    rw [instruction_40]
    simp [granted,accessAt,evalAddrMode,AddrMode.baseReg,savedOutput]
    exact w
  have run := run_effect (⟨40,by decide⟩ : Fin words.length) pc live image grant
  simp only [instruction_40] at run
  refine ⟨effect u (.str .X64 .x0 (.Offset savedOutput 0)),?_,?_,?_,?_,?_⟩
  · simpa [storeEvents,accessAt,evalAddrMode] using run
  all_goals simp [effect,evalAddrMode,pc,live,site,BitVec.add_assoc]

theorem StackGrant.store {sp p v : Address} {m : Memory} (st : StackGrant sp m) :
    StackGrant sp (m.write64 p v) :=
  ⟨st.low,st.high,st.aligned,fun i hi => write64_canRead _ _ _ _ _ (st.reads i hi),
   fun i hi => (canWrite_word _ _ _ _ _).trans (st.writes i hi),
   ⟨write64_canRead _ _ _ _ _ st.nestedRead.1,write64_canRead _ _ _ _ _ st.nestedRead.2⟩,
   ⟨(canWrite_word _ _ _ _ _).trans st.nestedWrite.1,
    (canWrite_word _ _ _ _ _).trans st.nestedWrite.2⟩⟩

theorem stack_output (b : Boundary base s extent table id es) :
    Disjoint (frame s) 96 (s.readReg64 output) 8 := by
  intro a ha hb
  apply upper_away b.stackOutput a hb
  obtain ⟨i,hi,eq⟩ := ha
  exact ⟨i,by omega,eq⟩

theorem frame_pop (s : State) : frame s + 160#64 = s.sp := by
  rw [frame,BitVec.add_assoc]
  exact BitVec.add_zero _

#print axioms store_word
end Libp2p.PeerFind.ARM64
