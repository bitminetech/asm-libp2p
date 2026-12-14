import Proofs.FanoutClearTopicARM64Memory
import Proofs.WantsPartialARM64Prefix

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def saved : List Reg := [.x29, .lr, x19, x20, x21, x22]

def spill (s : State) (n : Nat) : List (Addr × Addr) :=
  (List.range n).map fun i => (slot s i, s.readReg64 saved[i]!)

def spilled (s : State) (n : Nat) : Memory := writeWords s.mem (spill s n)

theorem spillInside {s : State} {n : Nat} (bound : n ≤ 9) {w : Addr × Addr}
    (member : w ∈ spill s n) {a : Addr} (within : Span w.1 8 a) : Span (frame s) 80 a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have small := List.mem_range.mp hi
  exact subspan (show 8*i + 8 ≤ 80 by omega) within

theorem spilledAgree (s : State) (n : Nat) (bound : n ≤ 9) {p : Addr} {extent : Nat}
    (separate : Disjoint p extent (frame s) 80) :
    Agree (spilled s n) s.mem p extent := by
  apply words_agree
  intro w written a inside within
  exact separate a inside (spillInside bound written within)

theorem frameNat (s : State) (bound : 80 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 80 :=
  BitVec.toNat_sub_of_le (show 80#64 ≤ s.sp from bound)

theorem frameAligned {s t : State} (sp : t.sp = frame s)
    (bound : 80 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) : t.spAligned = true := by
  apply (sp_alignment t).mpr
  rw [sp, frameNat s bound]
  omega

private theorem access0 {base : Addr} {s : State} (e : Entry base s) :
    observed s instructions[0]! = access base s 0 0 := by
  simp [observed, WantsPartial.ARM64.observed, access, instructions, evalAddrMode, frame,
    BitVec.sub_eq_add_neg, slot, address, site, e.pc, State.readReg64, State.readReg]

theorem pushFrame {base : Addr} {s : State} (e : Entry base s) :
    Step base s
      (((s.setMem (spilled s 2)).writeReg64 .sp (frame s)).setPC (site base 1))
      (access base s 0 0) := by
  have align := (sp_alignment s).mpr e.stackAligned
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa [slot, address] using e.stackWritable 0
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := e.stackWritable 1
  have modFrame : frame s = s.sp + 18446744073709551536#64 := by simp [frame, BitVec.sub_eq_add_neg]
  have pc := e.pc
  have pc0 : s.pc = site base 0 := by simpa [site, address] using pc
  have use : granted s instructions[0]! := by
    refine ⟨?_, fun _ => align⟩
    intro p n w member
    change (p, n, w) ∈ (observed s instructions[0]!).2 at member
    rw [access0 e] at member
    simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa [slot, address] using w0
    · exact w1
  have actual := wrapperStep 0 e.image e.running pc0 use
  change Step base s ((program base).evalInst instructions[0]! s) (observed s instructions[0]!) at actual
  rw [access0 e] at actual
  have effects : (program base).evalInst instructions[0]! s =
      (((s.setMem (spilled s 2)).writeReg64 .sp (frame s)).setPC (site base 1)) := by
    have spill2 : spilled s 2 = (s.mem.write64 (frame s) (s.readReg64 .x29)).write64
          (frame s + 8#64) (s.readReg64 .lr) := by
      change ((s.mem.write64 (slot s 0) (s.readReg64 .x29)).write64
        (slot s 1) (s.readReg64 .lr)) = _
      simp [slot, address]
    rw [modFrame] at w0 w1
    rw [spill2, modFrame]
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, w0, w1, Memory.writeSized,
      slot, address, site, State.advancePC, State.writeReg64, State.setPC, State.setMem, e.pc]
  rw [effects] at actual
  exact actual


theorem writeWords_canWrite (m : Memory) (words : List (Addr × Addr)) (p : Addr) (n : Nat) :
    (writeWords m words).canWrite p n = m.canWrite p n := by
  induction words generalizing m with
  | nil => rfl
  | cons w rest ih =>
    change (writeWords (m.write64 w.1 w.2) rest).canWrite p n = m.canWrite p n
    rw [ih]
    simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]

theorem prefixCode {base : Addr} {s : State} (e : Entry base s) {n : Nat} (bound : n ≤ 9) :
    HasImage base (spilled s n) :=
  wrapperImage (spilledAgree s n bound (fun a code stack => e.frameCode a stack code)) e.image

def entered (base : Addr) (s : State) : State :=
  ((s.setMem (spilled s 2)).writeReg64 .sp (frame s)).setPC (site base 1)

def fpSet (base : Addr) (s : State) : State :=
  ((entered base s).writeReg64 .x29 (frame s)).setPC (site base 2)

def savePair1 (base : Addr) (s : State) : State :=
  ((fpSet base s).setMem (spilled s 4)).setPC (site base 3)

def savePair2 (base : Addr) (s : State) : State :=
  ((savePair1 base s).setMem (spilled s 6)).setPC (site base 4)

theorem moveFrame {base : Addr} {s : State} (e : Entry base s) :
    Step base (entered base s) (fpSet base s) (access base s 0 1) := by
  have step := wrapperStep (s := entered base s) 1 (prefixCode e (by decide : 2 ≤ 9))
    e.running rfl ⟨by simp [observed, WantsPartial.ARM64.observed, instructions], trivial⟩
  change Step base (entered base s) ((program base).evalInst instructions[1]! (entered base s))
    (observed (entered base s) instructions[1]!) at step
  have effect : (program base).evalInst instructions[1]! (entered base s) = fpSet base s := by
    simp [instructions, Program.evalInst, execInstWithSvc, fpSet, entered,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC, State.setMem,
      State.advancePC, site, address, BitVec.add_assoc, evalAddSub, AddWithCarry64, BitVec.setWidth_add]
  rw [effect] at step
  exact step

theorem spill4 (s : State) :
    spilled s 4 = ((spilled s 2).write64 (slot s 2) (s.readReg64 x19)).write64
      (slot s 3) (s.readReg64 x20) := by rfl

theorem spill6 (s : State) :
    spilled s 6 = ((spilled s 4).write64 (slot s 4) (s.readReg64 x21)).write64
      (slot s 5) (s.readReg64 x22) := by rfl

theorem stackPair (base : Addr) (s : State) (offset : Addr) (a b : Reg)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + offset) 8 = true)
    (w1 : s.mem.canWrite (s.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (s.readReg64 a)).write64
        (s.sp + offset + 8) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem pair1 {base : Addr} {s : State} (e : Entry base s) :
    Step base (fpSet base s) (savePair1 base s) (access base s 0 2) := by
  have align := frameAligned (t := fpSet base s) rfl e.stackExtent e.stackAligned
  have w0 : (spilled s 2).canWrite (slot s 2) 8 = true := by
    rw [spilled, writeWords_canWrite]
    exact e.stackWritable 2
  have w1 : (spilled s 2).canWrite (slot s 3) 8 = true := by
    rw [spilled, writeWords_canWrite]
    exact e.stackWritable 3
  have observation : observed (fpSet base s) instructions[2]! = access base s 0 2 := by
    simp [observed, WantsPartial.ARM64.observed, instructions, access, evalAddrMode,
      fpSet, entered, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      slot, address, BitVec.add_assoc]
    rfl
  have permitted : granted (fpSet base s) instructions[2]! := by
    refine ⟨?_, fun _ => align⟩
    intro p n w seen
    change (p, n, w) ∈ (observed (fpSet base s) instructions[2]!).2 at seen
    rw [observation] at seen
    simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  have step := wrapperStep (s := fpSet base s) 2 (prefixCode e (by decide : 2 ≤ 9)) e.running rfl permitted
  change Step base (fpSet base s) ((program base).evalInst instructions[2]! (fpSet base s))
    (observed (fpSet base s) instructions[2]!) at step
  have effect : (program base).evalInst instructions[2]! (fpSet base s) = savePair1 base s := by
    change (program base).evalInst (.stp .W64 x19 x20 (.Offset .sp 16)) (fpSet base s) = _
    have hw0 : (fpSet base s).mem.canWrite ((fpSet base s).sp + 16#64) 8 = true := w0
    have hw1 : (fpSet base s).mem.canWrite ((fpSet base s).sp + 16#64 + 8#64) 8 = true := by
      simpa [slot, address, BitVec.add_assoc, fpSet, entered, State.writeReg64, State.writeReg] using w1
    rw [stackPair base _ 16 x19 x20 align hw0 hw1]
    simp [savePair1, spill4, fpSet, entered, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.setPC, State.setMem, State.advancePC, site, address, slot, BitVec.add_assoc, RegFile.read, RegFile.write]
  exact (effect ▸ observation ▸ step)

theorem pair2 {base : Addr} {s : State} (e : Entry base s) :
    Step base (savePair1 base s) (savePair2 base s) (access base s 0 3) := by
  have align := frameAligned (t := savePair1 base s) rfl e.stackExtent e.stackAligned
  have w0 : (spilled s 4).canWrite (slot s 4) 8 = true := by
    rw [spilled, writeWords_canWrite]
    exact e.stackWritable 4
  have w1 : (spilled s 4).canWrite (slot s 5) 8 = true := by
    rw [spilled, writeWords_canWrite]
    exact e.stackWritable 5
  have observation : observed (savePair1 base s) instructions[3]! = access base s 0 3 := by
    simp [observed, WantsPartial.ARM64.observed, instructions, access, evalAddrMode,
      savePair1, fpSet, entered, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      slot, address, BitVec.add_assoc]
    rfl
  have permitted : granted (savePair1 base s) instructions[3]! := by
    refine ⟨?_, fun _ => align⟩
    intro p n w seen
    change (p, n, w) ∈ (observed (savePair1 base s) instructions[3]!).2 at seen
    rw [observation] at seen
    simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  have step := wrapperStep (s := savePair1 base s) 3 (prefixCode e (by decide : 4 ≤ 9)) e.running rfl permitted
  change Step base (savePair1 base s) ((program base).evalInst instructions[3]! (savePair1 base s))
    (observed (savePair1 base s) instructions[3]!) at step
  have effect : (program base).evalInst instructions[3]! (savePair1 base s) = savePair2 base s := by
    change (program base).evalInst (.stp .W64 x21 x22 (.Offset .sp 32)) (savePair1 base s) = _
    have hw0 : (savePair1 base s).mem.canWrite ((savePair1 base s).sp + 32#64) 8 = true := w0
    have hw1 : (savePair1 base s).mem.canWrite ((savePair1 base s).sp + 32#64 + 8#64) 8 = true := by
      simpa [slot, address, BitVec.add_assoc, savePair1, fpSet, entered, State.writeReg64, State.writeReg] using w1
    rw [stackPair base _ 32 x21 x22 align hw0 hw1]
    simp [savePair2, spill6, spill4, savePair1, fpSet, entered, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.setPC, State.setMem, State.advancePC, site, address, slot, BitVec.add_assoc, RegFile.read, RegFile.write]
  exact (effect ▸ observation ▸ step)


def stateSet (base : Addr) (s : State) : State :=
  ((savePair2 base s).writeReg64 x19 (input s).state).setPC (site base 5)

def queryLoaded (base : Addr) (s : State) : State :=
  (((stateSet base s).writeReg64 x22 (s.mem.read64 (input s).query)).writeReg64 x20
    (s.mem.read64 (address (input s).query 8))).setPC (site base 6)

def topicSet (base : Addr) (s : State) : State :=
  ((queryLoaded base s).writeReg64 x20 (address (input s).state (input s).topicOffset)).setPC (site base 7)

def scanStart (base : Addr) (s : State) : State :=
  ((topicSet base s).writeReg64 x21 0).setPC (site base 8)

theorem noDataStep {base : Addr} {original s t : State} {i : Fin 33}
    (image : HasImage base s.mem) (running : s.status = .Running)
    (atSite : s.pc = site base i.val)
    (empty : (observed s instructions[i.val]!).2 = [])
    (noStack : (match instructions[i.val]! with
       | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .str _ _ mode | .ldr _ _ _ _ mode =>
         mode.baseReg = .sp → s.spAligned = true
       | _ => True))
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : access base original 0 i.val = (site base i.val, [])) :
    Step base s t (access base original 0 i.val) := by
  have grant : granted s instructions[i.val]! := by
    refine ⟨?_, noStack⟩
    intro a n w read
    rw [empty] at read
    contradiction
  have actual := wrapperStep i image running atSite grant
  have sees : observed s instructions[i.val]! = (site base i.val, []) :=
    Prod.ext atSite empty
  rw [effect, sees, ← observation] at actual
  exact actual

theorem loadState {base : Addr} {s : State} (e : Entry base s) :
    Step base (savePair2 base s) (stateSet base s) (access base s 0 4) := by
  refine noDataStep (s := savePair2 base s) (i := 4) (prefixCode e (by decide : 6 ≤ 9)) e.running rfl rfl trivial ?_ rfl
  change (program base).evalInst (.logicalShift .W64 .ORR x19 .xzr .x0 .LSL 0) (savePair2 base s) = _
  simp [Program.evalInst, execInstWithSvc, stateSet, savePair2, savePair1, fpSet,
    entered, input, State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
    State.setMem, State.advancePC, evalLogical, shiftVal, shift64, RegFile.read, RegFile.write, site, address, BitVec.add_assoc]

theorem readQuery {base : Addr} {s : State} (e : Entry base s) :
    Step base (stateSet base s) (queryLoaded base s) (access base s 0 5) := by
  have apart := fun a query frame => e.frameQuery a frame query
  have still := spilledAgree s 6 (by decide) apart
  have word0 := still.subspan (offset := 0) (size := 8) (by decide)
  have word1 := still.subspan (offset := 8) (size := 8) (by decide)
  have grant0 : (spilled s 6).canRead (input s).query 8 = true := by
    simpa [address] using word0.canRead.trans (e.queryReadable 0 8 (by decide))
  have grant1 : (spilled s 6).canRead (address (input s).query 8) 8 = true :=
    word1.canRead.trans (e.queryReadable 8 8 (by decide))
  have event : observed (stateSet base s) instructions[5]! = access base s 0 5 := by
    simp [observed, WantsPartial.ARM64.observed, instructions, access, evalAddrMode, slot, address,
      stateSet, savePair2, savePair1, fpSet, entered, input, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.setPC, State.setMem, RegFile.read, RegFile.write]
  have permission : granted (stateSet base s) instructions[5]! := by
    constructor
    · intro a n w inEvent
      change (a,n,w) ∈ (observed (stateSet base s) instructions[5]!).2 at inEvent
      rw [event] at inEvent
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inEvent
      rcases inEvent with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact grant0
      · exact grant1
    · change x1 = .sp → _
      intro impossible
      contradiction
  have step := wrapperStep (s := stateSet base s) 5 (prefixCode e (by decide : 6 ≤ 9)) e.running rfl permission
  change Step base (stateSet base s) ((program base).evalInst instructions[5]! (stateSet base s))
    (observed (stateSet base s) instructions[5]!) at step
  rw [event] at step
  have effect : (program base).evalInst instructions[5]! (stateSet base s) = queryLoaded base s := by
    have read0 : (spilled s 6).read64 (input s).query = s.mem.read64 (input s).query := by
      simpa [address] using word0.read64
    have read1 := word1.read64
    change (program base).evalInst (.ldp .W64 false x22 x20 (.Offset x1 0)) (stateSet base s) = _
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, queryLoaded, stateSet, savePair2, savePair1, fpSet,
      entered, input, State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
      State.setMem, State.advancePC, RegFile.read, RegFile.write, site, address,
      BitVec.add_assoc] at grant0 grant1 read0 read1 ⊢
    simp [grant0, grant1, read0, read1]
  rw [effect] at step
  exact step

theorem setTopicAddress {base : Addr} {s : State} (e : Entry base s) :
    Step base (queryLoaded base s) (topicSet base s) (access base s 0 6) := by
  refine noDataStep (s := queryLoaded base s) (i := 6) (prefixCode e (by decide : 6 ≤ 9)) e.running rfl rfl trivial ?_ rfl
  change (program base).evalInst (.addSubShift .W64 .ADD x20 x19 x20 .LSL 0) (queryLoaded base s) = _
  simp [Program.evalInst, execInstWithSvc, topicSet, queryLoaded, stateSet, savePair2,
    savePair1, fpSet, entered, input, Input.topicOffset, State.readReg64, State.readReg, State.writeReg64,
    State.writeReg, State.setPC, State.setMem, State.advancePC, RegFile.read, RegFile.write, site, address,
    BitVec.add_assoc, BitVec.ofNat_toNat, evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm, shiftVal, shift64]
  rw [BitVec.add_comm 4#64, BitVec.add_assoc]
  rfl

theorem clearIndex {base : Addr} {s : State} (e : Entry base s) :
    Step base (topicSet base s) (scanStart base s) (access base s 0 7) := by
  refine noDataStep (s := topicSet base s) (i := 7) (prefixCode e (by decide : 6 ≤ 9)) e.running rfl rfl trivial ?_ rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ x21 0 0) (topicSet base s) = _
  simp [Program.evalInst, execInstWithSvc, scanStart, topicSet, queryLoaded, stateSet,
    savePair2, savePair1, fpSet, entered, input, State.writeReg64, State.writeReg, State.setPC,
    State.setMem, State.advancePC, site, address, BitVec.add_assoc]

theorem prelude {base : Addr} {s : State} (e : Entry base s) :
    Retires base ((List.range 8).map (access base s 0)) s (scanStart base s) := by
  exact .next (pushFrame e) <| .next (moveFrame e) <| .next (pair1 e) <| .next (pair2 e) <|
    .next (loadState e) <| .next (readQuery e) <| .next (setTopicAddress e) <|
    .next (clearIndex e) (.done _)

end Libp2p.FanoutClearTopic.ARM64
