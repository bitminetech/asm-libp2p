import Proofs.PeerFindARM64Saved

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

def restoreSites : List (Fin words.length) :=
  [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩]

theorem instruction_41 : instructions[41]! = .moveWide .W64 .MOVZ .x0 0 0 := rfl
theorem instruction_42 : instructions[42]! = .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80) := rfl
theorem instruction_43 : instructions[43]! = .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64) := rfl
theorem instruction_44 : instructions[44]! = .ldp .W64 false savedOutput state (.Offset .sp 48) := rfl
theorem instruction_45 : instructions[45]! = .ldp .W64 false cursor remaining (.Offset .sp 32) := rfl
theorem instruction_46 : instructions[46]! = .ldp .W64 false query queryLength (.Offset .sp 16) := rfl
theorem instruction_47 : instructions[47]! = .ldp .W64 false .x29 .lr (.PostIndex .sp 160) := rfl
theorem instruction_48 : instructions[48]! = .ret .lr := rfl

def restoreEvents (base sp : Address) : List Event :=
  [(site base 41, []),
   (site base 42, [⟨sp + 80,8,false⟩,⟨sp + 88,8,false⟩]),
   (site base 43, [⟨sp + 64,8,false⟩,⟨sp + 72,8,false⟩]),
   (site base 44, [⟨sp + 48,8,false⟩,⟨sp + 56,8,false⟩]),
   (site base 45, [⟨sp + 32,8,false⟩,⟨sp + 40,8,false⟩]),
   (site base 46, [⟨sp + 16,8,false⟩,⟨sp + 24,8,false⟩]),
   (site base 47, [⟨sp,8,false⟩,⟨sp + 8,8,false⟩]),
   (site base 48, [])]

def Restored (s t : State) : Prop :=
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
  t.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) ∧
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
  t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
  t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
  t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧
  t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26) ∧
  t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27) ∧
  t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

theorem restore {base : Address} (s u : State) (pc : u.pc = site base 41)
    (live : u.status = .Running) (image : HasImage base u.mem)
    (st : StackGrant u.sp u.mem) (top : u.sp + 160#64 = s.sp)
    (savedRegs : Saved s u.sp u.mem) :
    let t := segment u restoreSites
    SegmentReady base u restoreSites ∧ eventsAt u restoreSites = restoreEvents base u.sp ∧
    t.pc = s.readReg64 .lr ∧ t.status = u.status ∧ t.mem = u.mem ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = 0#64 ∧ Restored s t := by
  have align : (u.sp &&& 15#64 == 0#64) = true :=
    (MplexHeader.ARM64.sp_alignment u).mpr st.aligned
  obtain ⟨s0,s8,s16,s24,s32,s40,s48,s56,s64,s72,s80,s88⟩ := savedRegs
  have r0 := st.reads 0 (by decide)
  have r8 := st.reads 8 (by decide)
  have r16 := st.reads 16 (by decide)
  have r24 := st.reads 24 (by decide)
  have r32 := st.reads 32 (by decide)
  have r40 := st.reads 40 (by decide)
  have r48 := st.reads 48 (by decide)
  have r56 := st.reads 56 (by decide)
  have r64 := st.reads 64 (by decide)
  have r72 := st.reads 72 (by decide)
  have r80 := st.reads 80 (by decide)
  have r88 := st.reads 88 (by decide)
  simp only [BitVec.add_zero] at r0 s0
  simp only [restoreSites,SegmentReady,eventsAt,segment,Fin.val_mk,
    instruction_41,instruction_42,instruction_43,instruction_44,instruction_45,
    instruction_46,instruction_47,instruction_48]
  simp [effect,write,updated,evalAddrMode,accessAt,granted,AddrMode.baseReg,site,restoreEvents,
    Restored,Reg.x0,Reg.x29,Reg.lr,cursor,remaining,state,query,queryLength,inputLength,output,
    savedOutput,BitVec.add_assoc,image,live,pc,top,State.spAligned,align,
    r0,r8,r16,r24,r32,r40,r48,r56,r64,r72,r80,r88,
    s0,s8,s16,s24,s32,s40,s48,s56,s64,s72,s80,s88] <;> repeat' first | apply And.intro | assumption

#print axioms restore
end Libp2p.PeerFind.ARM64
