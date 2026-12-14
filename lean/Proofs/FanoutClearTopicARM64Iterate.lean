import Proofs.FanoutClearTopicARM64Write

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def finishedRow (base : Addr) (s final : State) (n : Nat) : State :=
  if member ((input s).flags n) then countStored base s final n else flagsSelected base s final n

theorem rowActions {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Retires base ((if member ((input s).flags n) then [21,22,23,24,25] else []).map (access base s n))
      (flagsSelected base s final n) (finishedRow base s final n) := by
  cases hit : member ((input s).flags n) with
  | false => simpa [hit, finishedRow] using Retires.done (base := base) (flagsSelected base s final n)
  | true =>
    simp only [hit, finishedRow, if_true]
    exact .next (clearFlag e h r hit) (.next (storeFlag e h r valid)
      (.next (loadCount e h r valid) (.next (subtractCount e h r valid hit)
        (.next (storeCount e h r valid) (.done _)))))

theorem finishedMemory {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    (finishedRow base s final n).mem = activeMemory s (n+1) := by
  rw [← iterationMemory e h r valid]
  cases hit : member ((input s).flags n) <;> simp only [finishedRow, iterationWrites, hit, if_false, if_true, Bool.false_eq_true]
  · rfl
  · rfl

def nextIndex (base : Addr) (s final : State) (n : Nat) : State :=
  ((finishedRow base s final n).writeReg64 x21 (BitVec.ofNat 64 (n+1))).setPC (site base 27)

def nextHeader (base : Addr) (s final : State) (n : Nat) : State :=
  (nextIndex base s final n).setPC (site base 8)

private theorem nextImage {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    HasImage base (finishedRow base s final n).mem := by
  rw [finishedMemory e h r valid]
  have stack : Disjoint base 132 (frame s) 80 := fun a code stk => e.frameCode a stk code
  have state : Disjoint base 132 (input s).state (input s).bytes :=
    fun a code node => e.stateCode a node code
  exact wrapperImage ((localAgree (n+1) stack).trans (updatesFrame e.geometry _ (by omega) state))
    (prefixCode e (by decide : 6 ≤ 9))

theorem advanceRow {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Retires base ([26,27].map (access base s n)) (finishedRow base s final n) (nextHeader base s final n) := by
  let stage := finishedRow base s final n
  have reg : stage.readReg .W64 x21 = BitVec.ofNat 64 n := by
    change (finishedRow base s final n).readReg64 x21 = _
    cases hit : member ((input s).flags n) <;> simp only [finishedRow, hit, Bool.false_eq_true, if_true, if_false] <;>
      exact r.peerIndex
  have pc : stage.pc = site base 26 := by
    simp [stage, finishedRow, countStored, flagsSelected, State.setPC]
    split <;> rfl
  have status : stage.status = .Running := by
    change (finishedRow base s final n).status = _
    cases hit : member ((input s).flags n) <;> simp only [finishedRow, hit, Bool.false_eq_true, if_true, if_false] <;>
      exact r.running
  have image := nextImage e h r valid
  have first := wrapperStep (s := stage) 26 image status pc
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[26]! stage) (stage.pc, []) at first
  have step : (program base).evalInst instructions[26]! stage = nextIndex base s final n := by
    change (program base).evalInst (.addSubImm .W64 .ADD x21 x21 1 false) stage = _
    have next : stage.pc + 4#64 = site base 27 := by rw [pc]; simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 x21 (BitVec.ofNat 64 (n+1))).setPC (site base 27)
    simp [Program.evalInst, execInstWithSvc, evalAddSub, AddWithCarry64, reg, State.advancePC,
      State.writeReg, State.writeReg64, State.setPC, next, RegFile.write, BitVec.setWidth_add,
      BitVec.ofNat_add, BitVec.add_comm]
  rw [step, pc] at first
  let advance := nextIndex base s final n
  have image2 : HasImage base advance.mem := image
  have branch := wrapperStep (s := advance) 27 image2 status rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base advance ((program base).evalInst instructions[27]! advance) (access base s n 27) at branch
  have jump : (program base).evalInst instructions[27]! advance = nextHeader base s final n := by
    change (program base).evalInst (.b (-76)) advance = _
    have target : advance.pc + (-76#64) = site base 8 := by
      change base + 108#64 + (-76#64) = base + 32#64
      rw [BitVec.add_assoc]
      rfl
    change advance.setPC (advance.pc + (-76#64)) = advance.setPC _
    rw [target]
  rw [jump] at branch
  exact .next first (.next branch (.done _))

theorem nextInvariant {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Header base s (nextHeader base s final n) (n+1) := by
  refine ⟨by omega, rfl, ?_, ?_, ?_, ?_, rfl, ?_, finishedMemory e h r valid, ?_, ?_, ?_, ?_⟩
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.running
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.sp
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.state
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.topicAddress
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.topicIndex
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.fp
  · intro k keep
    have nz : k ≠ 0#5 := fun bad => keep (by simp [bad])
    have n9 : k ≠ 9#5 := fun bad => keep (by simp [bad])
    have n21 : k ≠ 21#5 := fun bad => keep (by simp [bad])
    cases hit : member ((input s).flags n) <;>
      simpa [nextHeader, nextIndex, finishedRow, hit, countStored, countSubtracted, countRead, flagStored,
        flagCleared, flagsSelected, flagsTested, flagsLoaded, flagsAddressSet, offsetLoaded,
        State.setPC, State.setMem, State.writeReg, State.writeReg64, State.readReg, State.readReg64,
        RegFile.write, RegFile.read, nz, n9, n21] using r.registers k keep
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.ambient
  · cases hit : member ((input s).flags n) <;> simpa only [nextHeader, nextIndex, finishedRow, hit, Bool.false_eq_true,
      if_true, if_false] using r.trace

theorem oneIteration {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (valid : n < (input s).peers) :
    ∃ u, Retires base (iteration base s n) t u ∧ Header base s u (n+1) := by
  obtain ⟨final, nested, returned⟩ := returnedLeaf e h valid
  have tests : Retires base ([16,17,18,19,20].map (access base s n)) final (flagsSelected base s final n) :=
    .next (loadOffset e h returned) (.next (selectFlags e h returned) (.next (loadFlags e h returned valid)
      (.next (testFlags e h returned) (.next (chooseFlags e h returned) (.done _)))))
  have suffix := tests.append ((rowActions e h returned valid).append (advanceRow e h returned valid))
  refine ⟨nextHeader base s final n, ?_, nextInvariant e h returned valid⟩
  have allSteps := (bridge e h valid).append (nested.append suffix)
  simpa only [iteration, List.append_assoc] using allSteps

end Libp2p.FanoutClearTopic.ARM64
