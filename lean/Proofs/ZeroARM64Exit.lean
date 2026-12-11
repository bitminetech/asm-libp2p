import Proofs.ZeroARM64Repeat

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

theorem wordExit {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 11) (short : (s.readReg64 .x4).toNat < 8) :
    let t := (s.setPState (compareFlags (s.readReg64 .x4) 8)).setPC (pcAt base 17)
    Run base [11, 12] s t := by
  let tested := (s.setPState (compareFlags (s.readReg64 .x4) 8)).advancePC
  have first : Run base [11] s tested := single 11 image live entry (by rfl)
  refine first.trans (single 12 image live ?_ ?_)
  · change s.pc + 4#64 = pcAt base 12
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
  · have effect := wordGuard base s
    dsimp only at effect
    rw [if_pos short] at effect
    have target : s.pc + 24#64 = pcAt base 17 := by
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
    rw [target] at effect
    exact effect

theorem byteExit {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 17) (empty : s.readReg64 .x4 = 0#64) :
    Run base [17] s (s.setPC (pcAt base 22)) := by
  refine single 17 image live entry ?_
  change (program base).evalInst instructions[17]! s = _
  rw [byteGuard, if_pos empty]
  apply congrArg s.setPC
  rw [entry]
  simp only [pcAt, BitVec.add_assoc]
  rfl

def exitSite (good : Bool) : Site := if good then 22 else 24

def returnSite (good : Bool) : Site := if good then 23 else 25

theorem returnStatus (good : Bool) {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base (exitSite good)) :
    let t := (s.writeReg64 .x0 (if good then 0#64 else 1#64)).setPC (s.readReg64 .lr)
    Run base [exitSite good, returnSite good] s t := by
  let status := (s.writeReg64 .x0 (if good then 0#64 else 1#64)).advancePC
  have first : Run base [exitSite good] s status :=
    single (exitSite good) image live entry (by cases good <;> rfl)
  have after : status.pc = pcAt base (returnSite good) := by
    change s.pc + 4#64 = _
    rw [entry]
    cases good <;> simp only [exitSite, returnSite, pcAt, BitVec.add_assoc] <;> rfl
  exact first.trans (single (returnSite good) image live after (by cases good <;> rfl))

end Libp2p.Zero.ARM64
