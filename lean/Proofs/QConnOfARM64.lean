import Proofs.QConnOfARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.QConnOf.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 12000000

private theorem observeAt {base : Addr} {initial s t : State} {q : Lookup} (i : Fin 26)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val])
    (event : observe s instructions[i.val] = eventAt base initial q i.val)
    (transition : effect i s = t) :
    ObservedStep (program base) s t (eventAt base initial q i.val) := by
  rw [← transition, ← instruction_effect base i s grant, ← event]
  apply ObservedStep.exec running _ (List.getElem_mem _ ) grant
  rw [pc]
  exact fetch_instruction loaded i

private theorem image_transport {base : Addr} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩


private theorem inRangeCarry {v c : Addr} {p : Prop} [Decidable p]
    (comparison : v.toNat < c.toNat ↔ p) :
    (compareFlags v c).c = !decide p := by
  rw [compare_carry]
  by_cases hp : p
  · have lt := comparison.mpr hp
    simp [hp, Nat.not_le.mpr lt]
  · have le : c.toNat ≤ v.toNat := Nat.le_of_not_gt fun lt => hp (comparison.mp lt)
    simp [hp, le]

private theorem outputImage {base : Addr} {s : State} {q : Lookup}
    (entry : Entry base s q) : HasImage base (referenceMemory s q) := by
  apply image_transport entry.loaded
  intro j
  apply write64_outside
  intro i
  exact (entry.codeSeparate i j).symm

theorem executes (base : Addr) (s : State) (q : Lookup) (entry : Entry base s q) :
    ∃ final, Retires (program base) (callTrace base s q) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s q ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5] →
        final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  have pc0 : a0.pc = base + 0#64 := by simpa using entry.pc
  have mapAddress : s.readReg64 .x0 + BitVec.ofNat 64 q.map +
      (BitVec.ofNat 64 q.key <<< (2 : Nat)) = stateAddr s q.mapOffset :=
    q.shiftedMapAddress (s.readReg64 .x0)
  have phaseAddress : s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 4#64 =
      stateAddr s (q.offset + phaseField) := by
    simp [stateAddr, phaseField, BitVec.ofNat_add, BitVec.add_assoc]
  have flagsAddress : s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 8#64 =
      stateAddr s (q.offset + flagsField) := by
    simp [stateAddr, flagsField, BitVec.ofNat_add, BitVec.add_assoc]
  have boundAddress : s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 1664#64 =
      stateAddr s (q.offset + QConnBind.handleInSlot) := by
    simp [stateAddr, QConnBind.handleInSlot, BitVec.ofNat_add, BitVec.add_assoc]

  let a1 := write a0 x1 q.handle
  have step0 : effect 0 a0 = a1 := by
    change write a0 x1 (s.mem.read64 (inputAddr s + 0#64)) = _
    rw [BitVec.add_zero, entry.handleWord]
  have pc1 : a1.pc = base + 4#64 := by
    change a0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (q := q) (s := a0) (t := a1)
    (by exact entry.loaded) (by exact entry.running) pc0
    (by change s.mem.canRead (inputAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.handleReadable) (by
      change (a0.pc, _) = (base + 0#64, _)
      rw [pc0]
      change (_, some (false, (inputAddr s + 0#64), 8)) = _; simp [eventAt, BitVec.add_zero]
      <;> rfl) step0
  let a2 := write a1 x3 (BitVec.ofNat 64 q.key)
  have step1 : effect 1 a1 = a2 := by
    change write a1 x3 (lowWord q.handle) = _
    rw [lowWord, q.keyWord]
  have pc2 : a2.pc = base + 8#64 := by
    change a1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have o1 := observeAt 1 (initial := s) (q := q) (s := a1) (t := a2)
    (by exact entry.loaded) (by exact entry.running) pc1
    (by trivial) (by
      change (a1.pc, _) = (base + 4#64, _)
      rw [pc1]
      <;> rfl) step1
  let a3 := write a2 x4 (BitVec.ofNat 64 q.geometry.count)
  have step2 : effect 2 a2 = a3 := by
    change write a2 x4 (s.mem.read64 (stateAddr s Conn.stateCountField)) = _
    rw [entry.countWord]
  have pc3 : a3.pc = base + 12#64 := by
    change a2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have o2 := observeAt 2 (initial := s) (q := q) (s := a2) (t := a3)
    (by exact entry.loaded) (by exact entry.running) pc2
    (by exact entry.countReadable) (by
      change (a2.pc, _) = (base + 8#64, _)
      rw [pc2]
      <;> rfl) step2
  let a4 := (a3.setPState (compareFlags (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count))).advancePC
  have step3 : effect 3 a3 = a4 := rfl
  have pc4 : a4.pc = base + 16#64 := by
    change a3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have o3 := observeAt 3 (initial := s) (q := q) (s := a3) (t := a4)
    (by exact entry.loaded) (by exact entry.running) pc3
    (by trivial) (by
      change (a3.pc, _) = (base + 12#64, _)
      rw [pc3]
      <;> rfl) step3
  have test4 : (a4.pstate.c) = !decide q.inMap := by
    exact inRangeCarry q.compareKey
  by_cases hMap : q.inMap
  · let a5 := a4.advancePC
    have step4 : effect 4 a4 = a5 := by
      change (if a4.pstate.c then a4.setPC (a4.pc + 72#64) else a4.advancePC) = _
      rw [test4]
      simp [hMap] <;> rfl
    have pc5 : a5.pc = base + 20#64 := by
      change a4.pc + 4#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (q := q) (s := a4) (t := a5)
      (by exact entry.loaded) (by exact entry.running) pc4
      (by trivial) (by
        change (a4.pc, _) = (base + 16#64, _)
        rw [pc4]
        <;> rfl) step4
    let a6 := write a5 x5 (BitVec.ofNat 64 q.map)
    have step5 : effect 5 a5 = a6 := by
      change write a5 x5 (s.mem.read64 (stateAddr s QConnBind.mapField)) = _
      rw [entry.mapWord]
    have pc6 : a6.pc = base + 24#64 := by
      change a5.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (q := q) (s := a5) (t := a6)
      (by exact entry.loaded) (by exact entry.running) pc5
      (by exact entry.mapReadable) (by
        change (a5.pc, _) = (base + 20#64, _)
        rw [pc5]
        <;> rfl) step5
    let a7 := write a6 x5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map)
    have step6 : effect 6 a6 = a7 := rfl
    have pc7 : a7.pc = base + 28#64 := by
      change a6.pc + 4#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have o6 := observeAt 6 (initial := s) (q := q) (s := a6) (t := a7)
      (by exact entry.loaded) (by exact entry.running) pc6
      (by trivial) (by
        change (a6.pc, _) = (base + 24#64, _)
        rw [pc6]
        <;> rfl) step6
    let a8 := write a7 x6 ((q.entry q.key).setWidth 64)
    have step7 : effect 7 a7 = a8 := by
      change write a7 x6 ((s.mem.read32 (s.readReg64 .x0 + BitVec.ofNat 64 q.map + (BitVec.ofNat 64 q.key <<< (2 : Nat)))).setWidth 64) = _
      rw [mapAddress, entry.indexWord hMap]
    have pc8 : a8.pc = base + 32#64 := by
      change a7.pc + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (q := q) (s := a7) (t := a8)
      (by exact entry.loaded) (by exact entry.running) pc7
      (by change s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 q.map + (BitVec.ofNat 64 q.key <<< (2 : Nat))) 4 = true; rw [mapAddress]; exact entry.indexReadable hMap) (by
        change (a7.pc, _) = (base + 28#64, _)
        rw [pc7]
        change (_, some (false, (s.readReg64 .x0 + BitVec.ofNat 64 q.map + (BitVec.ofNat 64 q.key <<< (2 : Nat))), 4)) = _; rw [mapAddress]
        <;> rfl) step7
    let a9 := (a8.setPState (compareFlags ((q.entry q.key).setWidth 64) (BitVec.ofNat 64 q.geometry.count))).advancePC
    have step8 : effect 8 a8 = a9 := rfl
    have pc9 : a9.pc = base + 36#64 := by
      change a8.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have o8 := observeAt 8 (initial := s) (q := q) (s := a8) (t := a9)
      (by exact entry.loaded) (by exact entry.running) pc8
      (by trivial) (by
        change (a8.pc, _) = (base + 32#64, _)
        rw [pc8]
        <;> rfl) step8
    have test9 : (a9.pstate.c) = !decide q.inRows := by
      exact inRangeCarry q.compareIndex
    by_cases hRows : q.inRows
    · let a10 := a9.advancePC
      have step9 : effect 9 a9 = a10 := by
        change (if a9.pstate.c then a9.setPC (a9.pc + 52#64) else a9.advancePC) = _
        rw [test9]
        simp [hRows] <;> rfl
      have pc10 : a10.pc = base + 40#64 := by
        change a9.pc + 4#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (q := q) (s := a9) (t := a10)
        (by exact entry.loaded) (by exact entry.running) pc9
        (by trivial) (by
          change (a9.pc, _) = (base + 36#64, _)
          rw [pc9]
          <;> rfl) step9
      let a11 := write a10 x7 (BitVec.ofNat 64 q.geometry.start)
      have step10 : effect 10 a10 = a11 := by
        change write a10 x7 (s.mem.read64 (stateAddr s Conn.stateStartField)) = _
        rw [entry.startWord]
      have pc11 : a11.pc = base + 44#64 := by
        change a10.pc + 4#64 = _
        rw [pc10, BitVec.add_assoc]
        rfl
      have o10 := observeAt 10 (initial := s) (q := q) (s := a10) (t := a11)
        (by exact entry.loaded) (by exact entry.running) pc10
        (by exact entry.startReadable) (by
          change (a10.pc, _) = (base + 40#64, _)
          rw [pc10]
          <;> rfl) step10
      let a12 := write a11 x8 1680
      have step11 : effect 11 a11 = a12 := rfl
      have pc12 : a12.pc = base + 48#64 := by
        change a11.pc + 4#64 = _
        rw [pc11, BitVec.add_assoc]
        rfl
      have o11 := observeAt 11 (initial := s) (q := q) (s := a11) (t := a12)
        (by exact entry.loaded) (by exact entry.running) pc11
        (by trivial) (by
          change (a11.pc, _) = (base + 44#64, _)
          rw [pc11]
          <;> rfl) step11
      let a13 := write a12 x7 (BitVec.ofNat 64 q.offset)
      have step12 : effect 12 a12 = a13 := by
        change write a12 x7 (BitVec.ofNat 64 q.geometry.start + (q.entry q.key).setWidth 64 * 1680#64) = _
        rw [q.offsetWord]
      have pc13 : a13.pc = base + 52#64 := by
        change a12.pc + 4#64 = _
        rw [pc12, BitVec.add_assoc]
        rfl
      have o12 := observeAt 12 (initial := s) (q := q) (s := a12) (t := a13)
        (by exact entry.loaded) (by exact entry.running) pc12
        (by trivial) (by
          change (a12.pc, _) = (base + 48#64, _)
          rw [pc12]
          <;> rfl) step12
      let a14 := write a13 x8 (s.readReg64 .x0 + BitVec.ofNat 64 q.offset)
      have step13 : effect 13 a13 = a14 := rfl
      have pc14 : a14.pc = base + 56#64 := by
        change a13.pc + 4#64 = _
        rw [pc13, BitVec.add_assoc]
        rfl
      have o13 := observeAt 13 (initial := s) (q := q) (s := a13) (t := a14)
        (by exact entry.loaded) (by exact entry.running) pc13
        (by trivial) (by
          change (a13.pc, _) = (base + 52#64, _)
          rw [pc13]
          <;> rfl) step13
      let a15 := write a14 x9 ((q.phase q.index).setWidth 64)
      have step14 : effect 14 a14 = a15 := by
        change write a14 x9 ((s.mem.read32 (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 4#64)).setWidth 64) = _
        rw [phaseAddress, entry.phaseWord hMap hRows]
      have pc15 : a15.pc = base + 60#64 := by
        change a14.pc + 4#64 = _
        rw [pc14, BitVec.add_assoc]
        rfl
      have o14 := observeAt 14 (initial := s) (q := q) (s := a14) (t := a15)
        (by exact entry.loaded) (by exact entry.running) pc14
        (by change s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 4#64) 4 = true; rw [phaseAddress]; exact entry.phaseReadable hMap hRows) (by
          change (a14.pc, _) = (base + 56#64, _)
          rw [pc14]
          change (_, some (false, (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 4#64), 4)) = _; rw [phaseAddress]
          <;> rfl) step14
      have test15 : (lowWord (a15.readReg64 x9) == 0) = !decide q.active := by
        change (lowWord ((q.phase q.index).setWidth 64) == 0) = _
        unfold lowWord Lookup.active
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        by_cases eq : q.phase q.index = 0
        · have ext : (q.phase q.index).setWidth 64 = 0 := (phase_eq_zero _).mpr eq
          rw [ext]
          simp [eq]
        · have nz := fun z => eq ((phase_eq_zero (q.phase q.index)).mp z)
          rw [show ((q.phase q.index).setWidth 64 == 0) = false from beq_eq_false_iff_ne.mpr nz]
          rw [decide_eq_true (show q.phase q.index ≠ 0 from eq)]
          rfl
      by_cases hActive : q.active
      · let a16 := a15.advancePC
        have step15 : effect 15 a15 = a16 := by
          change (if lowWord (a15.readReg64 x9) == 0 then a15.setPC (a15.pc + 28#64) else a15.advancePC) = _
          rw [test15]
          simp [hActive] <;> rfl
        have pc16 : a16.pc = base + 64#64 := by
          change a15.pc + 4#64 = _
          rw [pc15, BitVec.add_assoc]
          rfl
        have o15 := observeAt 15 (initial := s) (q := q) (s := a15) (t := a16)
          (by exact entry.loaded) (by exact entry.running) pc15
          (by trivial) (by
            change (a15.pc, _) = (base + 60#64, _)
            rw [pc15]
            <;> rfl) step15
        let a17 := write a16 x9 (q.flags q.index)
        have step16 : effect 16 a16 = a17 := by
          change write a16 x9 (s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 8#64)) = _
          rw [flagsAddress, entry.flagsWord hMap hRows hActive]
        have pc17 : a17.pc = base + 68#64 := by
          change a16.pc + 4#64 = _
          rw [pc16, BitVec.add_assoc]
          rfl
        have o16 := observeAt 16 (initial := s) (q := q) (s := a16) (t := a17)
          (by exact entry.loaded) (by exact entry.running) pc16
          (by change s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 8#64) 8 = true; rw [flagsAddress]; exact entry.flagsReadable hMap hRows hActive) (by
            change (a16.pc, _) = (base + 64#64, _)
            rw [pc16]
            change (_, some (false, (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 8#64), 8)) = _; rw [flagsAddress]
            <;> rfl) step16
        let a18 := (a17.setPState (tstFlags (q.flags q.index))).advancePC
        have step17 : effect 17 a17 = a18 := rfl
        have pc18 : a18.pc = base + 72#64 := by
          change a17.pc + 4#64 = _
          rw [pc17, BitVec.add_assoc]
          rfl
        have o17 := observeAt 17 (initial := s) (q := q) (s := a17) (t := a18)
          (by exact entry.loaded) (by exact entry.running) pc17
          (by trivial) (by
            change (a17.pc, _) = (base + 68#64, _)
            rw [pc17]
            <;> rfl) step17
        have test18 : (a18.pstate.z) = !decide q.quic := by
          change ((q.flags q.index &&& 1024#64) == 0) = _
          have meaning := quic_mask (q.flags q.index)
          change (_ ≠ 0 ↔ q.quic) at meaning
          by_cases h : q.quic
          · have nz := meaning.mpr h
            rw [show ((q.flags q.index &&& 1024#64) == 0) = false from beq_eq_false_iff_ne.mpr nz]
            simp [h]
          · have zero : q.flags q.index &&& 1024#64 = 0 := by
              exact Classical.byContradiction (fun nz => h (meaning.mp nz))
            simp [h, zero]
        by_cases hQuic : q.quic
        · let a19 := a18.advancePC
          have step18 : effect 18 a18 = a19 := by
            change (if a18.pstate.z then a18.setPC (a18.pc + 16#64) else a18.advancePC) = _
            rw [test18]
            simp [hQuic] <;> rfl
          have pc19 : a19.pc = base + 76#64 := by
            change a18.pc + 4#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (q := q) (s := a18) (t := a19)
            (by exact entry.loaded) (by exact entry.running) pc18
            (by trivial) (by
              change (a18.pc, _) = (base + 72#64, _)
              rw [pc18]
              <;> rfl) step18
          let a20 := write a19 x9 (q.boundHandle q.index)
          have step19 : effect 19 a19 = a20 := by
            change write a19 x9 (s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 1664#64)) = _
            rw [boundAddress, entry.boundWord hMap hRows hActive hQuic]
          have pc20 : a20.pc = base + 80#64 := by
            change a19.pc + 4#64 = _
            rw [pc19, BitVec.add_assoc]
            rfl
          have o19 := observeAt 19 (initial := s) (q := q) (s := a19) (t := a20)
            (by exact entry.loaded) (by exact entry.running) pc19
            (by change s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 1664#64) 8 = true; rw [boundAddress]; exact entry.boundReadable hMap hRows hActive hQuic) (by
              change (a19.pc, _) = (base + 76#64, _)
              rw [pc19]
              change (_, some (false, (s.readReg64 .x0 + BitVec.ofNat 64 q.offset + 1664#64), 8)) = _; rw [boundAddress]
              <;> rfl) step19
          let a21 := (a20.setPState (compareFlags (q.boundHandle q.index) q.handle)).advancePC
          have step20 : effect 20 a20 = a21 := rfl
          have pc21 : a21.pc = base + 84#64 := by
            change a20.pc + 4#64 = _
            rw [pc20, BitVec.add_assoc]
            rfl
          have o20 := observeAt 20 (initial := s) (q := q) (s := a20) (t := a21)
            (by exact entry.loaded) (by exact entry.running) pc20
            (by trivial) (by
              change (a20.pc, _) = (base + 80#64, _)
              rw [pc20]
              <;> rfl) step20
          have test21 : (a21.pstate.z) = decide q.matches := by
            change (compareFlags (q.boundHandle q.index) q.handle).z = _
            rw [Libp2p.ShellSize.ARM64.compare_zero]
            unfold Lookup.matches
            by_cases eq : q.boundHandle q.index = q.handle <;> simp [eq, beq_iff_eq]
          by_cases hMatches : q.matches
          · let a23 := a21.setPC (a21.pc + 8#64)
            have step21 : effect 21 a21 = a23 := by
              change (if a21.pstate.z then a21.setPC (a21.pc + 8#64) else a21.advancePC) = _
              rw [test21]
              simp [hMatches] <;> rfl
            have pc23 : a23.pc = base + 92#64 := by
              change a21.pc + 8#64 = _
              rw [pc21, BitVec.add_assoc]
              rfl
            have o21 := observeAt 21 (initial := s) (q := q) (s := a21) (t := a23)
              (by exact entry.loaded) (by exact entry.running) pc21
              (by trivial) (by
                change (a21.pc, _) = (base + 84#64, _)
                rw [pc21]
                <;> rfl) step21
            have resultWord : BitVec.ofNat 64 q.result = BitVec.ofNat 64 q.offset := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            let a24 := (a23.setMem (referenceMemory s q)).advancePC
            have step23 : effect 23 a23 = a24 := by
              change store a23 (resultAddr s) (BitVec.ofNat 64 q.offset) = _
              rw [← resultWord]
              rfl
            have pc24 : a24.pc = base + 96#64 := by
              change a23.pc + 4#64 = _
              rw [pc23, BitVec.add_assoc]
              rfl
            have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
              (by exact entry.loaded) (by exact entry.running) pc23
              (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
                change (a23.pc, _) = (base + 92#64, _)
                rw [pc23]
                change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
                <;> rfl) step23
            let a25 := write a24 .x0 0
            have step24 : effect 24 a24 = a25 := rfl
            have pc25 : a25.pc = base + 100#64 := by
              change a24.pc + 4#64 = _
              rw [pc24, BitVec.add_assoc]
              rfl
            have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
              (by exact outputImage entry) (by exact entry.running) pc24
              (by trivial) (by
                change (a24.pc, _) = (base + 96#64, _)
                rw [pc24]
                <;> rfl) step24
            let final := a25.setPC (s.readReg64 .lr)
            have step25 : effect 25 a25 = final := rfl
            have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
              (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
                change (a25.pc, _) = (base + 100#64, _)
                rw [pc25]
                rfl) step25
            refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25] := by
                simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches] <;> rfl
              simp only [callTrace, route, List.map_cons, List.map_nil]
              exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o19 (.next o20 (.next o21 (.next o23 (.next o24 (.next o25 (.done final)))))))))))))))))))))))))
            · intro i preserved
              simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
              obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
              simp [final, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a23, a24, a25, store, write,
                State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
                RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]
          · let a22 := a21.advancePC
            have step21 : effect 21 a21 = a22 := by
              change (if a21.pstate.z then a21.setPC (a21.pc + 8#64) else a21.advancePC) = _
              rw [test21]
              simp [hMatches] <;> rfl
            have pc22 : a22.pc = base + 88#64 := by
              change a21.pc + 4#64 = _
              rw [pc21, BitVec.add_assoc]
              rfl
            have o21 := observeAt 21 (initial := s) (q := q) (s := a21) (t := a22)
              (by exact entry.loaded) (by exact entry.running) pc21
              (by trivial) (by
                change (a21.pc, _) = (base + 84#64, _)
                rw [pc21]
                <;> rfl) step21
            let a23 := write a22 x7 0
            have step22 : effect 22 a22 = a23 := rfl
            have pc23 : a23.pc = base + 92#64 := by
              change a22.pc + 4#64 = _
              rw [pc22, BitVec.add_assoc]
              rfl
            have o22 := observeAt 22 (initial := s) (q := q) (s := a22) (t := a23)
              (by exact entry.loaded) (by exact entry.running) pc22
              (by trivial) (by
                change (a22.pc, _) = (base + 88#64, _)
                rw [pc22]
                <;> rfl) step22
            have resultWord : BitVec.ofNat 64 q.result = 0 := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            let a24 := (a23.setMem (referenceMemory s q)).advancePC
            have step23 : effect 23 a23 = a24 := by
              change store a23 (resultAddr s) 0 = _
              rw [← resultWord]
              rfl
            have pc24 : a24.pc = base + 96#64 := by
              change a23.pc + 4#64 = _
              rw [pc23, BitVec.add_assoc]
              rfl
            have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
              (by exact entry.loaded) (by exact entry.running) pc23
              (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
                change (a23.pc, _) = (base + 92#64, _)
                rw [pc23]
                change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
                <;> rfl) step23
            let a25 := write a24 .x0 0
            have step24 : effect 24 a24 = a25 := rfl
            have pc25 : a25.pc = base + 100#64 := by
              change a24.pc + 4#64 = _
              rw [pc24, BitVec.add_assoc]
              rfl
            have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
              (by exact outputImage entry) (by exact entry.running) pc24
              (by trivial) (by
                change (a24.pc, _) = (base + 96#64, _)
                rw [pc24]
                <;> rfl) step24
            let final := a25.setPC (s.readReg64 .lr)
            have step25 : effect 25 a25 = final := rfl
            have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
              (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
                change (a25.pc, _) = (base + 100#64, _)
                rw [pc25]
                rfl) step25
            refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by
                simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches] <;> rfl
              simp only [callTrace, route, List.map_cons, List.map_nil]
              exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o19 (.next o20 (.next o21 (.next o22 (.next o23 (.next o24 (.next o25 (.done final))))))))))))))))))))))))))
            · intro i preserved
              simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
              obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
              simp [final, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, store, write,
                State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
                RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]
        · let a22 := a18.setPC (a18.pc + 16#64)
          have step18 : effect 18 a18 = a22 := by
            change (if a18.pstate.z then a18.setPC (a18.pc + 16#64) else a18.advancePC) = _
            rw [test18]
            simp [hQuic] <;> rfl
          have pc22 : a22.pc = base + 88#64 := by
            change a18.pc + 16#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (q := q) (s := a18) (t := a22)
            (by exact entry.loaded) (by exact entry.running) pc18
            (by trivial) (by
              change (a18.pc, _) = (base + 72#64, _)
              rw [pc18]
              <;> rfl) step18
          let a23 := write a22 x7 0
          have step22 : effect 22 a22 = a23 := rfl
          have pc23 : a23.pc = base + 92#64 := by
            change a22.pc + 4#64 = _
            rw [pc22, BitVec.add_assoc]
            rfl
          have o22 := observeAt 22 (initial := s) (q := q) (s := a22) (t := a23)
            (by exact entry.loaded) (by exact entry.running) pc22
            (by trivial) (by
              change (a22.pc, _) = (base + 88#64, _)
              rw [pc22]
              <;> rfl) step22
          have resultWord : BitVec.ofNat 64 q.result = 0 := by
            simp [Lookup.result, hMap, hRows, hActive, hQuic]
          let a24 := (a23.setMem (referenceMemory s q)).advancePC
          have step23 : effect 23 a23 = a24 := by
            change store a23 (resultAddr s) 0 = _
            rw [← resultWord]
            rfl
          have pc24 : a24.pc = base + 96#64 := by
            change a23.pc + 4#64 = _
            rw [pc23, BitVec.add_assoc]
            rfl
          have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
            (by exact entry.loaded) (by exact entry.running) pc23
            (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
              change (a23.pc, _) = (base + 92#64, _)
              rw [pc23]
              change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
              <;> rfl) step23
          let a25 := write a24 .x0 0
          have step24 : effect 24 a24 = a25 := rfl
          have pc25 : a25.pc = base + 100#64 := by
            change a24.pc + 4#64 = _
            rw [pc24, BitVec.add_assoc]
            rfl
          have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
            (by exact outputImage entry) (by exact entry.running) pc24
            (by trivial) (by
              change (a24.pc, _) = (base + 96#64, _)
              rw [pc24]
              <;> rfl) step24
          let final := a25.setPC (s.readReg64 .lr)
          have step25 : effect 25 a25 = final := rfl
          have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
            (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
              change (a25.pc, _) = (base + 100#64, _)
              rw [pc25]
              rfl) step25
          refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25] := by
              simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic] <;> rfl
            simp only [callTrace, route, List.map_cons, List.map_nil]
            exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o22 (.next o23 (.next o24 (.next o25 (.done final)))))))))))))))))))))))
          · intro i preserved
            simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
            obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
            simp [final, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a22, a23, a24, a25, store, write,
              State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
              RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]
      · let a22 := a15.setPC (a15.pc + 28#64)
        have step15 : effect 15 a15 = a22 := by
          change (if lowWord (a15.readReg64 x9) == 0 then a15.setPC (a15.pc + 28#64) else a15.advancePC) = _
          rw [test15]
          simp [hActive] <;> rfl
        have pc22 : a22.pc = base + 88#64 := by
          change a15.pc + 28#64 = _
          rw [pc15, BitVec.add_assoc]
          rfl
        have o15 := observeAt 15 (initial := s) (q := q) (s := a15) (t := a22)
          (by exact entry.loaded) (by exact entry.running) pc15
          (by trivial) (by
            change (a15.pc, _) = (base + 60#64, _)
            rw [pc15]
            <;> rfl) step15
        let a23 := write a22 x7 0
        have step22 : effect 22 a22 = a23 := rfl
        have pc23 : a23.pc = base + 92#64 := by
          change a22.pc + 4#64 = _
          rw [pc22, BitVec.add_assoc]
          rfl
        have o22 := observeAt 22 (initial := s) (q := q) (s := a22) (t := a23)
          (by exact entry.loaded) (by exact entry.running) pc22
          (by trivial) (by
            change (a22.pc, _) = (base + 88#64, _)
            rw [pc22]
            <;> rfl) step22
        have resultWord : BitVec.ofNat 64 q.result = 0 := by
          simp [Lookup.result, hMap, hRows, hActive]
        let a24 := (a23.setMem (referenceMemory s q)).advancePC
        have step23 : effect 23 a23 = a24 := by
          change store a23 (resultAddr s) 0 = _
          rw [← resultWord]
          rfl
        have pc24 : a24.pc = base + 96#64 := by
          change a23.pc + 4#64 = _
          rw [pc23, BitVec.add_assoc]
          rfl
        have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
          (by exact entry.loaded) (by exact entry.running) pc23
          (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
            change (a23.pc, _) = (base + 92#64, _)
            rw [pc23]
            change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
            <;> rfl) step23
        let a25 := write a24 .x0 0
        have step24 : effect 24 a24 = a25 := rfl
        have pc25 : a25.pc = base + 100#64 := by
          change a24.pc + 4#64 = _
          rw [pc24, BitVec.add_assoc]
          rfl
        have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
          (by exact outputImage entry) (by exact entry.running) pc24
          (by trivial) (by
            change (a24.pc, _) = (base + 96#64, _)
            rw [pc24]
            <;> rfl) step24
        let final := a25.setPC (s.readReg64 .lr)
        have step25 : effect 25 a25 = final := rfl
        have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
          (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
            change (a25.pc, _) = (base + 100#64, _)
            rw [pc25]
            rfl) step25
        refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25] := by
            simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive] <;> rfl
          simp only [callTrace, route, List.map_cons, List.map_nil]
          exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o22 (.next o23 (.next o24 (.next o25 (.done final))))))))))))))))))))
        · intro i preserved
          simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
          obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
          simp [final, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a22, a23, a24, a25, store, write,
            State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
            RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]
    · let a22 := a9.setPC (a9.pc + 52#64)
      have step9 : effect 9 a9 = a22 := by
        change (if a9.pstate.c then a9.setPC (a9.pc + 52#64) else a9.advancePC) = _
        rw [test9]
        simp [hRows] <;> rfl
      have pc22 : a22.pc = base + 88#64 := by
        change a9.pc + 52#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (q := q) (s := a9) (t := a22)
        (by exact entry.loaded) (by exact entry.running) pc9
        (by trivial) (by
          change (a9.pc, _) = (base + 36#64, _)
          rw [pc9]
          <;> rfl) step9
      let a23 := write a22 x7 0
      have step22 : effect 22 a22 = a23 := rfl
      have pc23 : a23.pc = base + 92#64 := by
        change a22.pc + 4#64 = _
        rw [pc22, BitVec.add_assoc]
        rfl
      have o22 := observeAt 22 (initial := s) (q := q) (s := a22) (t := a23)
        (by exact entry.loaded) (by exact entry.running) pc22
        (by trivial) (by
          change (a22.pc, _) = (base + 88#64, _)
          rw [pc22]
          <;> rfl) step22
      have resultWord : BitVec.ofNat 64 q.result = 0 := by
        simp [Lookup.result, hMap, hRows]
      let a24 := (a23.setMem (referenceMemory s q)).advancePC
      have step23 : effect 23 a23 = a24 := by
        change store a23 (resultAddr s) 0 = _
        rw [← resultWord]
        rfl
      have pc24 : a24.pc = base + 96#64 := by
        change a23.pc + 4#64 = _
        rw [pc23, BitVec.add_assoc]
        rfl
      have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
        (by exact entry.loaded) (by exact entry.running) pc23
        (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
          change (a23.pc, _) = (base + 92#64, _)
          rw [pc23]
          change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
          <;> rfl) step23
      let a25 := write a24 .x0 0
      have step24 : effect 24 a24 = a25 := rfl
      have pc25 : a25.pc = base + 100#64 := by
        change a24.pc + 4#64 = _
        rw [pc24, BitVec.add_assoc]
        rfl
      have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
        (by exact outputImage entry) (by exact entry.running) pc24
        (by trivial) (by
          change (a24.pc, _) = (base + 96#64, _)
          rw [pc24]
          <;> rfl) step24
      let final := a25.setPC (s.readReg64 .lr)
      have step25 : effect 25 a25 = final := rfl
      have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
        (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
          change (a25.pc, _) = (base + 100#64, _)
          rw [pc25]
          rfl) step25
      refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22, 23, 24, 25] := by
          simp [path, Lookup.path, Lookup.stage, hMap, hRows] <;> rfl
        simp only [callTrace, route, List.map_cons, List.map_nil]
        exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o22 (.next o23 (.next o24 (.next o25 (.done final))))))))))))))
      · intro i preserved
        simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
        obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
        simp [final, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a22, a23, a24, a25, store, write,
          State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
          RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]
  · let a22 := a4.setPC (a4.pc + 72#64)
    have step4 : effect 4 a4 = a22 := by
      change (if a4.pstate.c then a4.setPC (a4.pc + 72#64) else a4.advancePC) = _
      rw [test4]
      simp [hMap] <;> rfl
    have pc22 : a22.pc = base + 88#64 := by
      change a4.pc + 72#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (q := q) (s := a4) (t := a22)
      (by exact entry.loaded) (by exact entry.running) pc4
      (by trivial) (by
        change (a4.pc, _) = (base + 16#64, _)
        rw [pc4]
        <;> rfl) step4
    let a23 := write a22 x7 0
    have step22 : effect 22 a22 = a23 := rfl
    have pc23 : a23.pc = base + 92#64 := by
      change a22.pc + 4#64 = _
      rw [pc22, BitVec.add_assoc]
      rfl
    have o22 := observeAt 22 (initial := s) (q := q) (s := a22) (t := a23)
      (by exact entry.loaded) (by exact entry.running) pc22
      (by trivial) (by
        change (a22.pc, _) = (base + 88#64, _)
        rw [pc22]
        <;> rfl) step22
    have resultWord : BitVec.ofNat 64 q.result = 0 := by
      simp [Lookup.result, hMap]
    let a24 := (a23.setMem (referenceMemory s q)).advancePC
    have step23 : effect 23 a23 = a24 := by
      change store a23 (resultAddr s) 0 = _
      rw [← resultWord]
      rfl
    have pc24 : a24.pc = base + 96#64 := by
      change a23.pc + 4#64 = _
      rw [pc23, BitVec.add_assoc]
      rfl
    have o23 := observeAt 23 (initial := s) (q := q) (s := a23) (t := a24)
      (by exact entry.loaded) (by exact entry.running) pc23
      (by change s.mem.canWrite (resultAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.writable) (by
        change (a23.pc, _) = (base + 92#64, _)
        rw [pc23]
        change (_, some (true, resultAddr s + 0#64, 8)) = _; simp [eventAt, BitVec.add_zero]
        <;> rfl) step23
    let a25 := write a24 .x0 0
    have step24 : effect 24 a24 = a25 := rfl
    have pc25 : a25.pc = base + 100#64 := by
      change a24.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    have o24 := observeAt 24 (initial := s) (q := q) (s := a24) (t := a25)
      (by exact outputImage entry) (by exact entry.running) pc24
      (by trivial) (by
        change (a24.pc, _) = (base + 96#64, _)
        rw [pc24]
        <;> rfl) step24
    let final := a25.setPC (s.readReg64 .lr)
    have step25 : effect 25 a25 = final := rfl
    have o25 := observeAt 25 (initial := s) (q := q) (s := a25) (t := final)
      (by exact outputImage entry) (by exact entry.running) pc25 (by trivial) (by
        change (a25.pc, _) = (base + 100#64, _)
        rw [pc25]
        rfl) step25
    refine ⟨final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · have route : path q = [0, 1, 2, 3, 4, 22, 23, 24, 25] := by
        simp [path, Lookup.path, Lookup.stage, hMap] <;> rfl
      simp only [callTrace, route, List.map_cons, List.map_nil]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o22 (.next o23 (.next o24 (.next o25 (.done final)))))))))
    · intro i preserved
      simp [List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
      obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩ := preserved
      simp [final, a0, a1, a2, a3, a4, a22, a23, a24, a25, store, write,
        State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, h0, h1, h3, h4, h5, h6, h7, h8, h9]

end Libp2p.QConnOf.ARM64
