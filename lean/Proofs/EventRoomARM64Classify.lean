import Proofs.EventRoomARM64Path

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags)
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → Reg := .gpr

def firstTag (base : Addr) (s : State) : State :=
  (s.writeReg64 (r 3) (kind s)).setPC (sitePC base 1)

theorem read_tag {base : Addr} {s : State} (entry : Entry base s) :
    Retires (program base) [evt base s 0] s (firstTag base s) := by
  obtain ⟨_, valid, _⟩ := entry.valid
  have fit : 8 + 8 ≤ (size s).toNat := valid.event.header
  have pc : s.pc = sitePC base 0 := by simpa [sitePC] using entry.pc
  exact retiring_load entry (Snapshot.initial s) 0 (r 3) .x1 8#64 (eventAddress s + 8#64)
    rfl pc (by decide) rfl (eventGrant entry fit) rfl

def compareState (base : Addr) (s t : State) (i : Nat) (tag : Addr) : State :=
  (t.setPState (compareFlags (kind s) tag)).setPC (sitePC base (i+1))

theorem firstTag_register (base : Addr) (s : State) :
    (firstTag base s).readReg64 (.gpr 3#5) = kind s := by
  simp [firstTag, r, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem firstTag_snapshot (base : Addr) (s : State) :
    Snapshot s (firstTag base s) :=
  ((Snapshot.initial s).write 3#5 (kind s) (by decide) (by decide) (by decide)).setPC _

theorem dispatch {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (known : t.readReg64 (.gpr 3#5) = kind s)
    (i : Fin 37) (branch : Fin 37) (tag : BitVec 12) (eqBranch : Bool) (distance : Nat)
    (pc : t.pc = sitePC base i.val) (fall : branch.val = i.val + 1)
    (cmp : instructions[i.val] = .addSubImm .W64 .SUBS .xzr (r 3) tag false)
    (next : instructions[branch.val] =
      .bCond (if eqBranch then .EQ else .NE) (BitVec.ofNat 64 (4 * distance)))
    (quietCompare : (evt base s i.val).2 = none)
    (quietBranch : (evt base s branch.val).2 = none) :
    let judged := compareState base s t i.val (tag.zeroExtend 64)
    let target := if (kind s == tag.zeroExtend 64) == eqBranch then branch.val + distance else branch.val + 1
    Retires (program base) [evt base s i.val, evt base s branch.val] t (judged.setPC (sitePC base target)) := by
  dsimp only
  have step := compare_tag entry snap i tag cmp pc known quietCompare
  let judged := compareState base s t i.val (tag.zeroExtend 64)
  have plc : judged.pc = sitePC base branch.val := by
    rw [fall]
    rfl
  have judgedSnap : Snapshot s judged := (snap.flags _).setPC _
  have judgedFlags : judged.pstate = compareFlags (kind s) (tag.zeroExtend 64) := rfl
  exact step.append (branch_tag entry judgedSnap branch _ eqBranch distance next plc judgedFlags quietBranch)

theorem first_dispatch {base : Addr} {s : State} (entry : Entry base s) :
    Retires (program base) [evt base s 0, evt base s 1, evt base s 2] s
      ((compareState base s (firstTag base s) 1 24#64).setPC
        (sitePC base (if kind s = 24#64 then 3 else 13))) := by
  have step := dispatch entry (firstTag_snapshot base s) (firstTag_register base s)
    1 2 24#12 false 11 rfl rfl rfl rfl rfl rfl
  have correct : (if (kind s == (24#12).zeroExtend 64) == false then 2+11 else 2+1) =
      (if kind s = 24#64 then 3 else 13) := by
    change (if (kind s == 24#64) == false then 13 else 3) = _
    by_cases same : kind s = 24#64
    · simp [same]
    · simp [beq_eq_false_iff_ne.mpr same, same]
  change Retires (program base) [evt base s 1, evt base s 2] (firstTag base s)
    ((compareState base s (firstTag base s) 1 24#64).setPC
      (sitePC base (if (kind s == (24#12).zeroExtend 64) == false then 2+11 else 2+1))) at step
  rw [correct] at step
  exact (read_tag entry).append step

end Libp2p.EventRoom.ARM64
