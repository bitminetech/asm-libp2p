import Proofs.EventRoomARM64Datagram

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags ambient)
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → Reg := .gpr

def selected (base : Addr) (s t : State) (cmp : Nat) (value : Addr) (dst : Nat) : State :=
  (compareState base s t cmp value).setPC (sitePC base dst)

theorem selected_reg {base : Addr} {s t : State} {cmp : Nat} {value : Addr} {dst : Nat}
    (known : t.readReg64 (r 3) = kind s) :
    (selected base s t cmp value dst).readReg64 (r 3) = kind s := known

theorem selected_snapshot {base : Addr} {s t : State} {cmp : Nat} {value : Addr} {dst : Nat}
    (snap : Snapshot s t) : Snapshot s (selected base s t cmp value dst) :=
  ((snap.flags _).setPC _).setPC _

theorem selected_step {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (known : t.readReg64 (r 3) = kind s)
    (cmp jump : Fin 37) (tag : BitVec 12) (onEqual : Bool) (distance dst : Nat)
    (pc : t.pc = sitePC base cmp.val) (fall : jump.val = cmp.val + 1)
    (compareOp : instructions[cmp.val] = .addSubImm .W64 .SUBS .xzr (r 3) tag false)
    (branchOp : instructions[jump.val] =
      .bCond (if onEqual then .EQ else .NE) (BitVec.ofNat 64 (4*distance)))
    (quietA : (evt base s cmp.val).2 = none) (quietB : (evt base s jump.val).2 = none)
    (target : (if (kind s == tag.zeroExtend 64) == onEqual then jump.val + distance else jump.val + 1) = dst) :
    Retires (program base) [evt base s cmp.val, evt base s jump.val] t
      (selected base s t cmp.val (tag.zeroExtend 64) dst) := by
  have run := dispatch entry snap known cmp jump tag onEqual distance pc fall compareOp branchOp quietA quietB
  dsimp only at run
  rw [target] at run
  exact run

theorem moved {base : Addr} {s t : State} (entry : Entry base s) (snap : Snapshot s t)
    (closed : Bool) (pc : t.pc = sitePC base (if closed then 33 else 31)) :
    let path := if closed then [33] else [31,32]
    let output := if closed then 16384#64 else 1024#64
    ∃ done, Retires (program base) (path.map (evt base s)) t done ∧
      Snapshot s done ∧ done.pc = sitePC base 34 ∧ done.readReg64 (r 6) = output := by
  cases closed with
  | false =>
    let a32 := (t.writeReg64 (r 6) 1024#64).setPC (sitePC base 32)
    let done := a32.setPC (sitePC base 34)
    have a : Retires (program base) [evt base s 31] t a32 := by
      apply pure entry snap 31 (op := .moveWide .W64 .MOVZ (r 6) 1024 0) rfl pc trivial rfl rfl
      change (t.writeReg64 (r 6) 1024#64).advancePC = _
      exact next_reg pc
    have after : Snapshot s a32 := (snap.write 6#5 _ (by decide) (by decide) (by decide)).setPC _
    have b : Retires (program base) [evt base s 32] a32 done := by
      apply pure entry after 32 (op := .b 8#64) rfl rfl trivial rfl rfl
      change a32.setPC (sitePC base 32 + 8#64) = _
      exact congrArg a32.setPC (pc_add base 32 2)
    exact ⟨done, a.append b, after.setPC _, rfl, regAfter _ _ (by decide)⟩
  | true =>
    let done := (t.writeReg64 (r 6) 16384#64).setPC (sitePC base 34)
    have a : Retires (program base) [evt base s 33] t done := by
      apply pure entry snap 33 (op := .moveWide .W64 .MOVZ (r 6) 16384 0) rfl pc trivial rfl rfl
      change (t.writeReg64 (r 6) 16384#64).advancePC = _
      exact next_reg pc
    exact ⟨done, a, (snap.write 6#5 _ (by decide) (by decide) (by decide)).setPC _,
      rfl, regAfter _ _ (by decide)⟩

theorem defaultResult (s : State) (h24 : kind s ≠ 24#64) (h4 : kind s ≠ 4#64)
    (h21 : kind s ≠ 21#64) :
    result s = if kind s = 6#64 ∨ kind s = 3#64 ∨ kind s = 8#64 then 16384#64 else 1024#64 := by
  have n24 := fun h => h24 ((tagNat _ 24 (by decide)).mp h)
  have n4 := fun h => h4 ((tagNat _ 4 (by decide)).mp h)
  have n21 := fun h => h21 ((tagNat _ 21 (by decide)).mp h)
  by_cases h6 : kind s = 6#64
  · have n6 := (tagNat _ 6 (by decide)).mpr h6
    simp [result, bytesNeeded, h6, input, n6]
  by_cases h3 : kind s = 3#64
  · have n3 := (tagNat _ 3 (by decide)).mpr h3
    simp [result, bytesNeeded, h3, input, n3]
  by_cases h8 : kind s = 8#64
  · have n8 := (tagNat _ 8 (by decide)).mpr h8
    simp [result, bytesNeeded, h8, input, n8]
  have n6 := fun h => h6 ((tagNat _ 6 (by decide)).mp h)
  have n3 := fun h => h3 ((tagNat _ 3 (by decide)).mp h)
  have n8 := fun h => h8 ((tagNat _ 8 (by decide)).mp h)
  unfold result bytesNeeded
  split <;> simp_all [input]

theorem serialToOutput {base : Addr} {s : State} (entry : Entry base s) :
    ∃ done, Retires (program base) (((path (kind s)).dropLast.dropLast.dropLast).map (evt base s)) s done ∧
      Snapshot s done ∧ done.pc = sitePC base 34 ∧ done.readReg64 (r 6) = result s := by
  by_cases eq24 : kind s = 24#64
  · let start := selected base s (firstTag base s) 1 24#64 3
    have first : Retires (program base) [evt base s 0, evt base s 1, evt base s 2] s start := by
      simpa only [eq24, if_pos rfl, selected, start] using first_dispatch entry
    obtain ⟨done, run, snap, pc, value⟩ :=
      datagram_executes entry (selected_snapshot (firstTag_snapshot base s)) eq24 (rfl : start.pc = _)
    exact ⟨done, by simpa [path, eq24, datagramTrace] using first.append run, snap, pc, value⟩
  let start := selected base s (firstTag base s) 1 24#64 13
  have first : Retires (program base) [evt base s 0, evt base s 1, evt base s 2] s start := by
    simpa only [eq24, if_false, selected, start] using first_dispatch entry
  have startSnap : Snapshot s start := selected_snapshot (firstTag_snapshot base s)
  have startReg : start.readReg64 (r 3) = kind s := selected_reg (firstTag_register base s)
  by_cases eq4 : kind s = 4#64
  · let recv := selected base s start 13 4#64 15
    have preludeRun : Retires (program base) [evt base s 13, evt base s 14] start recv := by
      apply selected_step entry startSnap startReg 13 14 4#12 false 5 15 rfl rfl rfl rfl rfl rfl
      change (if (kind s == 4#64) == false then 19 else 15) = 15
      simp [eq4]
    have run := scaled_executes entry (selected_snapshot startSnap) .receive eq4 (rfl : recv.pc = _)
    refine ⟨scaledState base .receive s recv, ?_, ?_, rfl, scaled_reference .receive s eq4⟩
    · simpa [path, eq24, eq4, Scaled.pc] using first.append (preludeRun.append run)
    · exact ((selected_snapshot startSnap).write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  let selected4 := selected base s start 13 4#64 19
  have test4 : Retires (program base) [evt base s 13, evt base s 14] start selected4 := by
    apply selected_step entry startSnap startReg 13 14 4#12 false 5 19 rfl rfl rfl rfl rfl rfl
    change (if (kind s == 4#64) == false then 19 else 15) = 19
    simp [beq_eq_false_iff_ne.mpr eq4]
  have snap4 : Snapshot s selected4 := selected_snapshot startSnap
  have reg4 : selected4.readReg64 (r 3) = kind s := selected_reg startReg
  by_cases eq21 : kind s = 21#64
  · let countPeers := selected base s selected4 19 21#64 21
    have preludeRun : Retires (program base) [evt base s 19, evt base s 20] selected4 countPeers := by
      apply selected_step entry snap4 reg4 19 20 21#12 false 5 21 rfl rfl rfl rfl rfl rfl
      change (if (kind s == 21#64) == false then 25 else 21) = 21
      simp [eq21]
    have run := scaled_executes entry (selected_snapshot snap4) .peers eq21 (rfl : countPeers.pc = _)
    refine ⟨scaledState base .peers s countPeers, ?_, ?_, rfl, scaled_reference .peers s eq21⟩
    · simpa [path, eq24, eq4, eq21, Scaled.pc] using first.append (test4.append (preludeRun.append run))
    · exact ((selected_snapshot snap4).write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  let nonScaled := selected base s selected4 19 21#64 25
  have test21 : Retires (program base) [evt base s 19, evt base s 20] selected4 nonScaled := by
    apply selected_step entry snap4 reg4 19 20 21#12 false 5 25 rfl rfl rfl rfl rfl rfl
    change (if (kind s == 21#64) == false then 25 else 21) = 25
    simp [beq_eq_false_iff_ne.mpr eq21]
  have ns : Snapshot s nonScaled := selected_snapshot snap4
  have nr : nonScaled.readReg64 (r 3) = kind s := selected_reg reg4
  have reference := defaultResult s eq24 eq4 eq21
  by_cases eq6 : kind s = 6#64
  · let found6 := selected base s nonScaled 25 6#64 33
    have branch : Retires (program base) [evt base s 25, evt base s 26] nonScaled found6 := by
      apply selected_step entry ns nr 25 26 6#12 true 7 33 rfl rfl rfl rfl rfl rfl
      change (if (kind s == 6#64) == true then 33 else 27) = 33
      simp [eq6]
    obtain ⟨done, run, stable, pc, room⟩ := moved entry (selected_snapshot ns) true (rfl : found6.pc = _)
    refine ⟨done, ?_, stable, pc, ?_⟩
    · simpa [path, eq24, eq4, eq21, eq6] using first.append (test4.append (test21.append (branch.append (run))))
    · simpa [reference, eq6] using room
  let after6 := selected base s nonScaled 25 6#64 27
  have test6 : Retires (program base) [evt base s 25, evt base s 26] nonScaled after6 := by
    apply selected_step entry ns nr 25 26 6#12 true 7 27 rfl rfl rfl rfl rfl rfl
    change (if (kind s == 6#64) == true then 33 else 27) = 27
    simp [beq_eq_false_iff_ne.mpr eq6]
  have snap6 : Snapshot s after6 := selected_snapshot ns
  have reg6 : after6.readReg64 (r 3) = kind s := selected_reg nr
  by_cases eq3 : kind s = 3#64
  · let found3 := selected base s after6 27 3#64 33
    have branch : Retires (program base) [evt base s 27, evt base s 28] after6 found3 := by
      apply selected_step entry snap6 reg6 27 28 3#12 true 5 33 rfl rfl rfl rfl rfl rfl
      change (if (kind s == 3#64) == true then 33 else 29) = 33
      simp [eq3]
    obtain ⟨done, run, stable, pc, room⟩ := moved entry (selected_snapshot snap6) true (rfl : found3.pc = _)
    refine ⟨done, ?_, stable, pc, ?_⟩
    · simpa [path, eq24, eq4, eq21, eq6, eq3] using first.append (test4.append (test21.append (test6.append (branch.append (run)))))
    · simpa [reference, eq3] using room
  let after3 := selected base s after6 27 3#64 29
  have test3 : Retires (program base) [evt base s 27, evt base s 28] after6 after3 := by
    apply selected_step entry snap6 reg6 27 28 3#12 true 5 29 rfl rfl rfl rfl rfl rfl
    change (if (kind s == 3#64) == true then 33 else 29) = 29
    simp [beq_eq_false_iff_ne.mpr eq3]
  have snap3 : Snapshot s after3 := selected_snapshot snap6
  have reg3 : after3.readReg64 (r 3) = kind s := selected_reg reg6
  by_cases eq8 : kind s = 8#64
  · let found8 := selected base s after3 29 8#64 33
    have branch : Retires (program base) [evt base s 29, evt base s 30] after3 found8 := by
      apply selected_step entry snap3 reg3 29 30 8#12 true 3 33 rfl rfl rfl rfl rfl rfl
      change (if (kind s == 8#64) == true then 33 else 31) = 33
      simp [eq8]
    obtain ⟨done, run, stable, pc, room⟩ := moved entry (selected_snapshot snap3) true (rfl : found8.pc = _)
    refine ⟨done, ?_, stable, pc, ?_⟩
    · simpa [path, eq24, eq4, eq21, eq6, eq3, eq8] using first.append (test4.append (test21.append (test6.append (test3.append (branch.append (run))))))
    · simpa [reference, eq8] using room
  let after8 := selected base s after3 29 8#64 31
  have test8 : Retires (program base) [evt base s 29, evt base s 30] after3 after8 := by
    apply selected_step entry snap3 reg3 29 30 8#12 true 3 31 rfl rfl rfl rfl rfl rfl
    change (if (kind s == 8#64) == true then 33 else 31) = 31
    simp [beq_eq_false_iff_ne.mpr eq8]
  have snap8 : Snapshot s after8 := selected_snapshot snap3
  obtain ⟨done, run, stable, pc, room⟩ := moved entry snap8 false (rfl : after8.pc = _)
  refine ⟨done, ?_, stable, pc, ?_⟩
  · simpa [path, eq24, eq4, eq21, eq6, eq3, eq8] using first.append (test4.append (test21.append (test6.append (test3.append (test8.append (run))))))
  · simpa [reference, eq6, eq3, eq8] using room

end Libp2p.EventRoom.ARM64
