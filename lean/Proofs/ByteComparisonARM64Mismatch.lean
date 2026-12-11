import Proofs.ByteComparisonARM64Finish

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x6 x7)

def BoundsSide.fails (side : BoundsSide) (s : State) : Prop :=
  side.badOffset s ∨ side.badLength s

instance (side : BoundsSide) (s : State) : Decidable (side.fails s) := by
  unfold BoundsSide.fails
  infer_instance

theorem BoundsSide.exit_pc (side : BoundsSide) (base : Address) (s : State) :
    (side.exit base s).pc = if side.fails s then pcAt base 18 else pcAt base side.nextSite := by
  by_cases off : side.badOffset s
  · simp [exit, fails, off, State.setPC]
  · by_cases len : side.badLength s
    · simp [exit, fails, off, len, State.setPC]
    · simp [exit, fails, off, len, State.setPC]

theorem BoundsSide.exit_mem (side : BoundsSide) (base : Address) (s : State) :
    (side.exit base s).mem = s.mem := by
  unfold exit
  split
  all_goals rfl

theorem BoundsSide.exit_live (side : BoundsSide) (base : Address) (s : State) :
    (side.exit base s).status = s.status := by
  unfold exit
  split
  all_goals rfl

theorem BoundsSide.exit_argument (side : BoundsSide) (base : Address) (s : State)
    (arg : Reg) (notSix : arg ≠ x6) (notSeven : arg ≠ x7) :
    (side.exit base s).readReg64 arg = s.readReg64 arg := by
  unfold exit
  cases arg with
  | gpr i =>
    have six : i ≠ 6#5 := by
      intro h
      subst i
      exact notSix rfl
    have seven : i ≠ 7#5 := by
      intro h
      subst i
      exact notSeven rfl
    split <;> simp [afterSub, State.readReg64, State.writeReg64, State.setPC, State.setPState,
      RegFile.read, RegFile.write, six, seven]
  | sp => split <;> rfl
  | xzr => split <;> rfl

theorem BoundsSide.keeps_right (base : Address) (s : State) :
    BoundsSide.right.fails (BoundsSide.left.exit base s) ↔ BoundsSide.right.fails s := by
  have regs := BoundsSide.left.exit_argument base s .x0 (by decide) (by decide)
  have right := BoundsSide.left.exit_argument base s x5 (by decide) (by decide)
  have mem := BoundsSide.left.exit_mem base s
  simp only [fails, badOffset, badLength, extent, start, length, BoundsSide.lengthReg, regs, right, mem]

def afterBounds (base : Address) (s : State) : State :=
  let l := BoundsSide.left.exit base s
  if BoundsSide.left.fails s then l else BoundsSide.right.exit base l

def boundsEvents (base : Address) (s : State) : List Event :=
  BoundsSide.left.events base s ++
    if BoundsSide.left.fails s then [] else BoundsSide.right.events base s

def boundsValid (s : State) : Prop :=
  ¬BoundsSide.left.fails s ∧ ¬BoundsSide.right.fails s

instance (s : State) : Decidable (boundsValid s) := by unfold boundsValid; infer_instance

theorem bounds_pc (base : Address) (s : State) :
    (afterBounds base s).pc = if boundsValid s then pcAt base 15 else pcAt base 18 := by
  unfold afterBounds
  by_cases l : BoundsSide.left.fails s
  · simp [l, BoundsSide.exit_pc, boundsValid]
  · by_cases r : BoundsSide.right.fails s
    · have r' := (BoundsSide.keeps_right base s).mpr r
      simp [l, r, r', BoundsSide.exit_pc, boundsValid]
    · have r' : ¬BoundsSide.right.fails (BoundsSide.left.exit base s) := fun h => r ((BoundsSide.keeps_right base s).mp h)
      simp [l, r, r', BoundsSide.exit_pc, boundsValid, BoundsSide.nextSite]

theorem bounds_mem (base : Address) (s : State) : (afterBounds base s).mem = s.mem := by
  unfold afterBounds
  split <;> simp only [BoundsSide.exit_mem]

theorem bounds_live (base : Address) (s : State) : (afterBounds base s).status = s.status := by
  unfold afterBounds
  split <;> simp only [BoundsSide.exit_live]

theorem bounds_arg (base : Address) (s : State) (reg : Reg)
    (notSix : reg ≠ x6) (notSeven : reg ≠ x7) :
    (afterBounds base s).readReg64 reg = s.readReg64 reg := by
  unfold afterBounds
  split
  · exact BoundsSide.exit_argument _ _ _ _ notSix notSeven
  · exact (BoundsSide.exit_argument _ _ _ _ notSix notSeven).trans
      (BoundsSide.exit_argument _ _ _ _ notSix notSeven)

theorem validate_both {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (pc : s.pc = pcAt base 5)
    (live : s.status = .Running)
    (left0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (left1 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (right0 : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (right1 : s.mem.canRead (s.readReg64 .x0 + 16#64 + 8#64) 8 = true) :
    Run base (boundsEvents base s) s (afterBounds base s) := by
  have loadL0 : s.mem.canRead (s.readReg64 .x0 + BoundsSide.left.offset) 8 = true := by
    simpa [BoundsSide.offset] using left0
  have loadL1 : s.mem.canRead (s.readReg64 .x0 + BoundsSide.left.offset + 8#64) 8 = true := by
    simpa [BoundsSide.offset] using left1
  have left := validateSide .left image pc live loadL0 loadL1
  by_cases bad : BoundsSide.left.fails s
  · simpa only [boundsEvents, afterBounds, if_pos bad, List.append_nil] using left
  · let t := BoundsSide.left.exit base s
    have pcT : t.pc = pcAt base BoundsSide.right.loadSite := by
      simp only [t, BoundsSide.exit_pc, if_neg bad, BoundsSide.nextSite, BoundsSide.loadSite]
    have liveT : t.status = .Running := by
      simpa only [t, BoundsSide.exit_live] using live
    have imageT : ImageLoaded base t.mem := by
      simpa only [t, BoundsSide.exit_mem] using image
    have argT : t.readReg64 .x0 = s.readReg64 .x0 :=
      BoundsSide.left.exit_argument base s .x0 (by decide) (by decide)
    have loadR0 : t.mem.canRead (t.readReg64 .x0 + BoundsSide.right.offset) 8 = true := by
      rw [argT]
      simpa only [t, BoundsSide.exit_mem, BoundsSide.offset] using right0
    have loadR1 : t.mem.canRead (t.readReg64 .x0 + BoundsSide.right.offset + 8#64) 8 = true := by
      rw [argT]
      simpa only [t, BoundsSide.exit_mem, BoundsSide.offset] using right1
    have right := validateSide .right imageT pcT liveT loadR0 loadR1
    have off : BoundsSide.right.badOffset t ↔ BoundsSide.right.badOffset s := by
      simp only [BoundsSide.badOffset, BoundsSide.extent, BoundsSide.start, argT]
      rw [show t.mem = s.mem from BoundsSide.left.exit_mem base s]
    have event : BoundsSide.right.events base t = BoundsSide.right.events base s := by
      simp only [BoundsSide.events, argT, off]
    rw [event] at right
    simpa only [boundsEvents, afterBounds, if_neg bad] using left.trans right

end Libp2p.ByteComparison.ARM64
