import Proofs.EventRoomARM64Compute

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

private abbrev r : BitVec 5 → Reg := .gpr

def datagramTrace (base : Addr) (s : State) : List Access :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (evt base s)

theorem datagram_executes {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (tag : kind s = 24#64) (pc : t.pc = sitePC base 3) :
    ∃ done, Retires (program base) (datagramTrace base s) t done ∧ Snapshot s done ∧
      done.pc = sitePC base 34 ∧ done.readReg64 (r 6) = result s := by
  let a4 := (t.writeReg64 (r 4) (size s)).setPC (sitePC base 4)
  let a5 := (a4.writeReg64 (r 5) (quicOffset s)).setPC (sitePC base 5)
  let a6 := (a5.writeReg64 (r 5) (quicAddress s)).setPC (sitePC base 6)
  let a7 := (a6.writeReg64 (r 6) (quicSize s)).setPC (sitePC base 7)
  let a8 := (a7.writeReg64 (r 6) (quicSize s - 24#64)).setPC (sitePC base 8)
  let a9 := (a8.writeReg64 (r 7) (quicUsed s)).setPC (sitePC base 9)
  let free := quicSize s - 24#64 - quicUsed s
  let a10 := (a9.writeReg64 (r 6) free).setPC (sitePC base 10)
  let a11 := (a10.setPState (compareFlags free (size s))).setPC (sitePC base 11)
  let a12 := (a11.writeReg64 (r 6) (result s)).setPC (sitePC base 12)
  let done := a12.setPC (sitePC base 34)
  have s4 : Snapshot s a4 := (snap.write 4#5 _ (by decide) (by decide) (by decide)).setPC _
  have s5 : Snapshot s a5 := (s4.write 5#5 _ (by decide) (by decide) (by decide)).setPC _
  have s6 : Snapshot s a6 := (s5.write 5#5 _ (by decide) (by decide) (by decide)).setPC _
  have s7 : Snapshot s a7 := (s6.write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  have s8 : Snapshot s a8 := (s7.write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  have s9 : Snapshot s a9 := (s8.write 7#5 _ (by decide) (by decide) (by decide)).setPC _
  have s10 : Snapshot s a10 := (s9.write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  have s11 : Snapshot s a11 := (s10.flags _).setPC _
  have s12 : Snapshot s a12 := (s11.write 6#5 _ (by decide) (by decide) (by decide)).setPC _
  obtain ⟨_, valid, _⟩ := entry.valid
  have stateFit := (valid.quic ((tagNat _ 24 (by decide)).mpr tag)).reads_fit.1
  have action3 : Retires (program base) [evt base s 3] t a4 := by
    have addr : t.readReg64 .x1 + 0#64 = eventAddress s := by rw [snap.event, BitVec.add_zero]
    have permit : t.mem.canRead (eventAddress s) 8 = true := by
      rw [snap.mem]
      have lower : 16 ≤ (size s).toNat := valid.event.header
      simpa only [BitVec.add_zero] using eventGrant entry (offset := 0) (by omega)
    exact retiring_load entry snap 3 (r 4) .x1 0#64 _ rfl pc (by decide) addr permit rfl
  have action4 : Retires (program base) [evt base s 4] a4 a5 := by
    have addr : a4.readReg64 .x0 + 1504#64 = stateAddress s + 1504#64 := by rw [s4.state]
    have permit : a4.mem.canRead (stateAddress s + 1504#64) 8 = true := by
      rw [s4.mem]
      exact stateGrant entry stateFit
    exact retiring_load entry s4 4 (r 5) .x0 1504#64 _ rfl rfl (by decide) addr permit rfl
  have action5 : Retires (program base) [evt base s 5] a5 a6 := by
    apply pure entry s5 5 (op := .addSubShift .W64 .ADD (r 5) .x0 (r 5) .LSL 0) rfl rfl
      trivial rfl rfl
    change (a5.writeReg64 (r 5) (AddWithCarry64 (a5.readReg64 .x0)
      (a5.readReg64 (r 5) <<< 0) false).1).advancePC = _
    rw [BitVec.shiftLeft_zero, add, s5.state, regAfter _ _ (by decide), next_reg (rfl : a5.pc = sitePC base 5)]
    rfl
  have action6 : Retires (program base) [evt base s 6] a6 a7 := by
    have addr : a6.readReg64 (r 5) + 0#64 = quicAddress s := by
      rw [regAfter _ _ (by decide), BitVec.add_zero]
    have permit : a6.mem.canRead (quicAddress s) 8 = true := by
      rw [s6.mem]
      simpa only [BitVec.add_zero] using quicGrant entry tag (offset := 0) (by decide)
    exact retiring_load entry s6 6 (r 6) (r 5) 0#64 _ rfl rfl (by decide) addr permit rfl
  have action7 : Retires (program base) [evt base s 7] a7 a8 := by
    apply pure entry s7 7 (op := .addSubImm .W64 .SUB (r 6) (r 6) 24 false) rfl rfl trivial rfl rfl
    change (a7.writeReg64 (r 6) ((AddWithCarry64 (a7.readReg64 (r 6)) (~~~24#64) true).1)).advancePC = _
    rw [sub, regAfter _ _ (by decide), next_reg (rfl : a7.pc = sitePC base 7)]
  have action8 : Retires (program base) [evt base s 8] a8 a9 := by
    have kept : a8.readReg64 (r 5) = quicAddress s := by
      simp [a8, a7, a6, r, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    have addr : a8.readReg64 (r 5) + 16#64 = quicAddress s + 16#64 := by rw [kept]
    have permit : a8.mem.canRead (quicAddress s + 16#64) 8 = true := by
      rw [s8.mem]
      exact quicGrant entry tag (offset := 16) (by decide)
    exact retiring_load entry s8 8 (r 7) (r 5) 16#64 _ rfl rfl (by decide) addr permit rfl
  have action9 : Retires (program base) [evt base s 9] a9 a10 := by
    apply pure entry s9 9 (op := .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl trivial rfl rfl
    have kept : a9.readReg64 (r 6) = quicSize s - 24#64 := by
      simp [a9, a8, r, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    change (a9.writeReg64 (r 6) ((AddWithCarry64 (a9.readReg64 (r 6))
      (~~~(a9.readReg64 (r 7) <<< 0)) true).1)).advancePC = _
    rw [BitVec.shiftLeft_zero, sub, kept, regAfter _ _ (by decide), next_reg (rfl : a9.pc = sitePC base 9)]
  have action10 : Retires (program base) [evt base s 10] a10 a11 := by
    apply pure entry s10 10 (op := .addSubShift .W64 .SUBS .xzr (r 6) (r 4) .LSL 0) rfl rfl trivial rfl rfl
    have kept : a10.readReg64 (r 4) = size s := by
      simp [a10, a9, a8, a7, a6, a5, a4, r, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write]
    change (a10.setPState (compareFlags (a10.readReg64 (r 6)) (a10.readReg64 (r 4) <<< 0))).setPC
      (sitePC base 10 + 4#64) = _
    rw [BitVec.shiftLeft_zero, kept, regAfter _ _ (by decide), pc_next base 10]
  have action11 : Retires (program base) [evt base s 11] a11 a12 := by
    apply pure entry s11 11 (op := .condSelect .W64 .CSINV (r 6) .xzr .xzr .CS) rfl rfl trivial rfl rfl
    have carried : a11.pstate.c = decide (size s ≤ free) := compare_carry free (size s)
    have computed := datagram_word entry tag
    have selected : (program base).evalInst (.condSelect .W64 .CSINV (r 6) .xzr .xzr .CS) a11 =
        (a11.writeReg64 (r 6) (if a11.pstate.c then 0#64 else 0xffffffffffffffff#64)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds,
        State.readReg, State.writeReg, State.readReg64]
    rw [selected]
    have data : (if a11.pstate.c then 0#64 else 0xffffffffffffffff#64) = result s := by
      simpa only [carried, decide_eq_true_eq, free] using computed
    rw [data, next_reg (rfl : a11.pc = sitePC base 11)]
  have action12 : Retires (program base) [evt base s 12] a12 done := by
    apply pure entry s12 12 (op := .b 88#64) rfl rfl trivial rfl rfl
    change a12.setPC (sitePC base 12 + 88#64) = _
    exact congrArg a12.setPC (pc_add base 12 22)
  exact ⟨done, action3.append (action4.append (action5.append (action6.append
    (action7.append (action8.append (action9.append (action10.append (action11.append action12)))))))),
    s12.setPC _, rfl, regAfter _ _ (by decide)⟩

end Libp2p.EventRoom.ARM64
