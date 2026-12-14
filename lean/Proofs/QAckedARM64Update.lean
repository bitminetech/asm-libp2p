import Proofs.QAckedARM64Frame

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Disjoint subspan)
open QStreamOf.ARM64 (write load store)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

omit placement in
theorem result_slot (q : QStreamOf.Lookup) (present : q.result ≠ 0) : q.result = q.slot := by
  obtain ⟨key, index, live, same⟩ := q.result_eq_offset.mp present
  simp only [QStreamOf.Lookup.result, key, index, live, same, if_true, if_pos live]

private abbrev x9 : Reg := .gpr 9
private abbrev x10 : Reg := .gpr 10

def update_body (base : Val) (s : State) (q : QStreamOf.Lookup) (t : State) : State :=
  if q.result = 0 then atUpdate base s q t
  else
    let ready := atUpdate base s q t
    let addressed := (write ready .x0 (field s q.slot)).setPC (site base 18)
    let flown := (write addressed x9 (s.mem.read64 (flight s q))).setPC (site base 19)
    let counted := (write flown x10 (count s)).setPC (site base 20)
    let value := remainingWord (s.mem.read64 (flight s q)) (count s)
    (store (subtracted base counted) (flight s q) value).setPC (site base 24)

private theorem read_grant {base : Val} {t : State} {i : Fin 32} {p : Val}
    (observe : observed t instructions[i.val]! = (site base i, [(p, 8, false)]))
    (permission : t.mem.canRead p 8 = true)
    (align : match instructions[i.val]! with
      | .ldr .W64 .X64 false _ mode => mode.baseReg ≠ .sp
      | _ => False) : granted t instructions[i.val]! := by
  refine ⟨?_, ?_⟩
  · intro a n w seen
    rw [observe] at seen
    simp at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    exact permission
  · generalize ins : instructions[i.val]! = instr at *
    cases instr <;> simp_all [AddrMode.baseReg]
    split at align <;> simp_all

private theorem permission_flight {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (present : q.result ≠ 0) :
    (lookupMemory s q).canRead (flight s q) 8 = true ∧
    (lookupMemory s q).canWrite (flight s q) 8 = true ∧
    (lookupMemory s q).read64 (flight s q) = s.mem.read64 (flight s q) := by
  have bounds := (flight_fits q present).1
  refine ⟨lookup_canRead s q _ _ (e.flightRead present), ?_, ?_⟩
  · rw [lookup_canWrite]
    exact e.flightWrite present
  · exact ((lookup_agree s q e.stateFrame).subspan bounds).read64

private theorem count_value {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) : (lookupMemory s q).read64 (ack s + 8#64) = count s := by
  exact ((lookup_agree s q e.ackFrame).subspan (offset := 8) (size := 8) (by decide)).read64

theorem compact_miss {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result))
    (miss : q.result = 0) : (update_body base s q t).mem = referenceMemory s q := by
  have mem := (lookup_exact h).1
  simp [update_body, miss, atUpdate, afterLookup, write, State.setPC, State.advancePC,
    State.writeReg64, mem, referenceMemory, lookupMemory, changedWord]


theorem present_steps {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result))
    (present : q.result ≠ 0) :
    Retires base [
      (site base 17, []), (site base 18, [(flight s q, 8, false)]),
      (site base 19, [(ack s + 8#64, 8, false)]), (site base 20, []),
      (site base 21, []), (site base 22, []), (site base 23, [(flight s q, 8, true)])]
      (atUpdate base s q t) (update_body base s q t) := by
  obtain ⟨mem, _, _, status, input, state⟩ := lookup_exact h
  obtain ⟨readFlight, writeFlight, valueFlight⟩ := permission_flight e present
  have readCount := lookup_canRead s q _ _ e.countRead
  have valueCount := count_value e
  have result := result_slot q present
  have image : HasImage base t.mem := mem.symm ▸ lookup_preserves_image e
  have live : t.status = .Running := status.trans e.running
  let a := atUpdate base s q t
  let b := (write a .x0 (field s q.slot)).setPC (site base 18)
  let c := (write b x9 (s.mem.read64 (flight s q))).setPC (site base 19)
  let d := (write c x10 (count s)).setPC (site base 20)
  let u := compared base d
  let v := selected base d
  let w := subtracted base d
  let value := remainingWord (s.mem.read64 (flight s q)) (count s)
  have startPC : a.pc = site base 17 := by simp [a, atUpdate, present, State.setPC]
  have step17 : Retires base [(site base 17, [])] a b := by
    apply one 17 (s := a) live startPC image
    · change granted a (.addSubShift .W64 .ADD .x0 (.gpr 20) .x0 .LSL 0)
      simp [granted, observed]
    · refine (add_offset_reg base a .x0 (.gpr 20) .x0).trans ?_
      have readState : a.readReg64 (.gpr 20) = node s := by
        change t.readReg64 (.gpr 20) = _
        exact state
      have readOffset : a.readReg64 .x0 = BitVec.ofNat 64 q.result := by
        simp [a, atUpdate, afterLookup, write, State.setPC, State.readReg64, State.writeReg64,
          State.advancePC, RegFile.read, RegFile.write]
      rw [readState, readOffset, result]
      change (a.writeReg64 .x0 (field s q.slot)).setPC (a.pc + 4#64) = b
      rw [startPC, pc_next]
      rfl
    · change (a.pc, []) = _
      rw [startPC]
  have addressFlight : b.readReg64 .x0 + 360#64 = flight s q := by
    have value : b.readReg64 .x0 = field s q.slot := by
      simp [b, write, State.setPC, State.readReg64, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write]
    rw [value, flight, field, field, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have step18 : Retires base [(site base 18, [(flight s q, 8, false)])] b c := by
    have observation : observed b instructions[18]! = (site base 18, [(flight s q, 8, false)]) := by
      change (b.pc, [(b.readReg64 .x0 + 360#64, 8, false)]) = _
      rw [addressFlight]
      rfl
    apply one 18 (s := b) live rfl image
    · apply read_grant (i := 18) observation (mem.symm ▸ readFlight)
      change Reg.x0 ≠ .sp
      decide
    · have permission : b.mem.canRead (b.readReg64 .x0 + 360#64) 8 = true := by
        rw [addressFlight]
        exact mem.symm ▸ readFlight
      refine (load_effect base b x9 .x0 360 (fun contra => False.elim (by cases contra)) permission).trans ?_
      change load b x9 (b.readReg64 .x0 + 360#64) = _
      rw [addressFlight, load]
      change write b x9 (t.mem.read64 (flight s q)) = c
      rw [mem, valueFlight]
      change (b.writeReg64 x9 _).setPC (site base 18 + 4#64) = _
      rw [pc_next]
      rfl
    · exact observation
  have addressCount : c.readReg64 (.gpr 19) + 8#64 = ack s + 8#64 := by
    have readInput : c.readReg64 (.gpr 19) = t.readReg64 (.gpr 19) := by
      simp [c, b, a, atUpdate, afterLookup, write, State.setPC, State.advancePC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    rw [readInput, input]
  have step19 : Retires base [(site base 19, [(ack s + 8#64, 8, false)])] c d := by
    have observation : observed c instructions[19]! = (site base 19, [(ack s + 8#64, 8, false)]) := by
      change (c.pc, [(c.readReg64 (.gpr 19) + 8#64, 8, false)]) = _
      rw [addressCount]
      rfl
    apply one 19 (s := c) live rfl image
    · apply read_grant (i := 19) observation (mem.symm ▸ readCount)
      change Reg.gpr 19 ≠ .sp
      decide
    · have permission : c.mem.canRead (c.readReg64 (.gpr 19) + 8#64) 8 = true := by
        rw [addressCount]
        exact mem.symm ▸ readCount
      refine (load_effect base c x10 (.gpr 19) 8 (fun contra => False.elim (by cases contra)) permission).trans ?_
      change load c x10 (c.readReg64 (.gpr 19) + 8#64) = _
      rw [addressCount, load]
      change write c x10 (t.mem.read64 (ack s + 8#64)) = d
      rw [mem, valueCount]
      change (c.writeReg64 x10 _).setPC (site base 19 + 4#64) = _
      rw [pc_next]
      rfl
    · exact observation
  have uPC : u.pc = site base 21 := by
    rw [show u = compared base d by rfl, compared_effect]
    change site base 20 + 4#64 = _
    rw [pc_next]
  have vPC : v.pc = site base 22 := by
    rw [show v = selected base d by rfl, selected_effect]
    change u.pc + 4#64 = _
    rw [uPC, pc_next]
  have wPC : w.pc = site base 23 := by
    rw [show w = subtracted base d by rfl, subtracted_effect]
    change v.pc + 4#64 = _
    rw [vPC, pc_next]
  have step20 : Retires base [(site base 20, [])] d u := by
    apply one 20 (s := d) live rfl image
    · change granted d (.addSubShift .W64 .SUBS .xzr x10 x9 .LSL 0)
      simp [granted, observed]
    · rfl
    · rfl
  have step21 : Retires base [(site base 21, [])] u v := by
    apply one 21 (s := u) live uPC image
    · change granted u (.condSelect .W64 .CSEL x10 x10 x9 .CC)
      simp [granted, observed]
    · rfl
    · change (u.pc, []) = _
      rw [uPC]
  have step22 : Retires base [(site base 22, [])] v w := by
    apply one 22 (s := v) live vPC image
    · change granted v (.addSubShift .W64 .SUB x9 x9 x10 .LSL 0)
      simp [granted, observed]
    · rfl
    · change (v.pc, []) = _
      rw [vPC]
  have wAddress : w.readReg64 .x0 + 360#64 = flight s q := by
    have sameAddr : w.readReg64 .x0 = b.readReg64 .x0 := by
      have wEffect := subtracted_effect base d
      have vEffect := selected_effect base d
      have uEffect := compared_effect base d
      change (subtracted base d).readReg64 .x0 = _
      rw [wEffect, vEffect, uEffect]
      simp [State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setPState,
        RegFile.read, RegFile.write, d, c, write, x9, x10]
    rwa [sameAddr]
  have wValue : w.readReg64 x9 = value := by
    change (subtracted base d).readReg64 x9 = _
    rw [subtracted_effect]
    simp [d, c, write, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, value, x9, x10]
  have step23 : Retires base [(site base 23, [(flight s q, 8, true)])] w (update_body base s q t) := by
    have observation : observed w instructions[23]! = (site base 23, [(flight s q, 8, true)]) := by
      change (w.pc, [(w.readReg64 .x0 + 360#64, 8, true)]) = _
      rw [wPC, wAddress]
    apply one 23 (s := w) live wPC image
    · refine ⟨?_, ?_⟩
      · intro addr n flag seen
        change (addr, n, flag) ∈ (observed w instructions[23]!).2 at seen
        rw [observation] at seen
        simp at seen
        obtain ⟨rfl, rfl, rfl⟩ := seen
        exact mem.symm ▸ writeFlight
      · change Reg.x0 = .sp → _
        intro contra
        cases contra
    · have permission : w.mem.canWrite (w.readReg64 .x0 + 360#64) 8 = true := by
        rw [wAddress]
        exact mem.symm ▸ writeFlight
      refine (store_effect base w x9 .x0 360 (fun contra => False.elim (by cases contra)) permission).trans ?_
      change store w (w.readReg64 .x0 + 360#64) (w.readReg64 x9) = _
      rw [wAddress, wValue]
      unfold update_body
      rw [if_neg present]
      change ((w.setMem (w.mem.write64 _ _)).setPC (w.pc + 4#64)) =
        (store w (flight s q) value).setPC (site base 24)
      rw [wPC, pc_next]
      rfl
    · exact observation
  exact step17.append (step18.append (step19.append (step20.append
    (step21.append (step22.append step23)))))


structure ReadyToRestore (base : Val) (s u : State) (q : QStreamOf.Lookup) : Prop where
  pc : u.pc = site base 24
  sp : u.sp = frame s
  mem : u.mem = referenceMemory s q
  status : u.status = s.status
  ambient : VarintLength.ARM64.ambient u = VarintLength.ARM64.ambient { s with sp := frame s }
  fixed : ∀ i : BitVec 5, 18 ≤ i.toNat → u.readReg64 (.gpr i) = (ready base s).readReg64 (.gpr i)

theorem update_post {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result)) :
    ReadyToRestore base s (update_body base s q t) q := by
  obtain ⟨mem, _, sp, status, _, _⟩ := lookup_exact h
  have leafExit := h
  obtain ⟨_, _, _, _, _, _, calleeAmbient, preserved⟩ := h
  have sameAmbient : VarintLength.ARM64.ambient t = VarintLength.ARM64.ambient { s with sp := frame s } := by
    rw [calleeAmbient]
    rfl
  have gpr (i : BitVec 5) (abi : 18 ≤ i.toNat) :
      t.readReg64 (.gpr i) = (ready base s).readReg64 (.gpr i) := by
    apply preserved
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro excluded
    rcases excluded with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬18 ≤ (0#5).toNat) abi
    · exact (by decide : ¬18 ≤ (1#5).toNat) abi
    · exact (by decide : ¬18 ≤ (3#5).toNat) abi
    · exact (by decide : ¬18 ≤ (4#5).toNat) abi
    · exact (by decide : ¬18 ≤ (5#5).toNat) abi
  constructor
  · by_cases miss : q.result = 0 <;>
      simp [update_body, miss, atUpdate, store, State.setPC]
  · by_cases miss : q.result = 0
    · simpa [update_body, miss, atUpdate, afterLookup, write, State.setPC, State.writeReg64,
        State.advancePC] using sp
    · unfold update_body
      rw [if_neg miss]
      simp [subtracted_effect, selected_effect, compared_effect, store, atUpdate, afterLookup,
        write, State.setMem, State.setPC, State.writeReg64, State.setPState, State.advancePC, sp, x9, x10]
  · by_cases miss : q.result = 0
    · exact compact_miss leafExit miss
    · rw [reference_hit s q miss]
      unfold update_body
      rw [if_neg miss]
      simp [subtracted_effect, selected_effect, compared_effect, store, atUpdate, afterLookup,
        write, State.setMem, State.setPC, State.writeReg64, State.setPState, State.advancePC, mem, x9, x10]
  · by_cases miss : q.result = 0
    · simpa [update_body, miss, atUpdate, afterLookup, write, State.setPC, State.writeReg64,
        State.advancePC] using status
    · unfold update_body
      rw [if_neg miss]
      simp [subtracted_effect, selected_effect, compared_effect, store, atUpdate, afterLookup,
        write, State.setMem, State.setPC, State.writeReg64, State.setPState, State.advancePC, status, x9, x10]
  · by_cases miss : q.result = 0
    · simpa [update_body, miss, atUpdate, afterLookup, write, State.setPC, State.writeReg64,
        State.advancePC, VarintLength.ARM64.ambient] using sameAmbient
    · unfold update_body
      rw [if_neg miss]
      simpa [subtracted_effect, selected_effect, compared_effect, store, atUpdate, afterLookup,
        write, State.setMem, State.setPC, State.writeReg64, State.setPState, State.advancePC,
        VarintLength.ARM64.ambient, x9, x10] using sameAmbient
  · intro i abi
    have ne (n : BitVec 5) (small : n.toNat < 18) : i ≠ n := by
      intro eq
      exact Nat.not_lt_of_ge abi (eq.symm ▸ small)
    have ne0 : i ≠ 0#5 := ne 0 (by decide)
    have ne9 : i ≠ 9#5 := ne 9 (by decide)
    have ne10 : i ≠ 10#5 := ne 10 (by decide)
    have preserve := gpr i abi
    by_cases miss : q.result = 0
    · simpa [update_body, miss, atUpdate, afterLookup, write, State.setPC, State.writeReg64,
        State.advancePC, State.readReg64, RegFile.read, RegFile.write, if_neg ne0]
        using preserve
    · unfold update_body
      rw [if_neg miss]
      simpa [subtracted_effect, selected_effect, compared_effect, store, atUpdate, afterLookup,
        write, State.setMem, State.setPC, State.writeReg64, State.setPState, State.advancePC,
        State.readReg64, RegFile.read, RegFile.write, if_neg ne0, if_neg ne9, if_neg ne10, x9, x10] using preserve

theorem update_steps {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result)) :
    Retires base (updateTrace base s q) t (update_body base s q t) := by
  unfold updateTrace
  by_cases miss : q.result = 0
  · simp only [miss, if_true, List.append_nil]
    have branch := reaches_update e h
    simpa only [update_body, if_pos miss] using branch
  · simp only [if_neg miss]
    exact (reaches_update e h).append (present_steps e h miss)

end Libp2p.QAcked.ARM64
