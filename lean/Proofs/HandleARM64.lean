import Proofs.HandleARM64Steps

namespace Libp2p.Handle.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (write64_outside ambient)

private theorem observeAt {base : Val} {s : State} (i : Fin 11)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : permitted s instructions[i.val]) :
    ObservedStep base s (effect i s) (observation s instructions[i.val]) := by
  rw [← instruction_effect base i s grant]
  apply ObservedStep.exec i running _ grant
  rw [pc]
  exact fetch_instruction loaded i

theorem Retires.append {base : Val} {a b c : State} {first second : List Access}
    (left : Retires base first a b) (right : Retires base second b c) :
    Retires base (first ++ second) a c := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 11) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

private theorem preserve_code (base : BitVec 64) (s : State) {extent : Nat} {pick : Selection extent} (entry : Entry base s extent pick) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 44 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

open Libp2p.Slot (record_range)

def beforeStore (s : State) : State :=
  effect 7 (effect 6 (effect 5 (effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s)))))))

def finalState (s : State) : State := effect 10 (effect 9 (effect 8 (beforeStore s)))

set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem refinement {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    let final := finalState s
    Retires base (trace base s pick) s final ∧ final.readReg64 .x0 = 0 ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
      final.trace = s.trace ∧ final.mem = referenceMemory s pick ∧ ambient final = ambient s := by
  let p1 := effect 0 s
  let p2 := effect 1 p1
  let p3 := effect 2 p2
  let p4 := effect 3 p3
  let p5 := effect 4 p4
  let p6 := effect 5 p5
  let p7 := effect 6 p6
  let p8 := effect 7 p7
  let p9 := effect 8 p8
  let p10 := effect 9 p9
  let p11 := effect 10 p10
  have headerRead := entry.stateRead _ (record_range pick.table pick.valid pick.inside).2.2.1
  have value : p8.readReg64 x4 = result s pick := by
    change machineValue (scaled (s.mem.read64 (s.readReg64 .x1))
      (s.mem.read64 (s.readReg64 .x1 + 8)) (s.mem.read64 (s.readReg64 .x1 + 16)))
      (s.mem.read64 (s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x1))) = _
    rw [entry.descriptor0, entry.descriptor1, entry.descriptor2]
    exact machine_reference pick (header s pick)
  have written : p9.mem = referenceMemory s pick := by
    change p8.mem.write64 (p8.readReg64 x2) (p8.readReg64 x4) = _
    rw [value]
    rfl
  have loaded : HasImage base p9.mem := by
    rw [written]
    exact preserve_code base s entry _
  have h0 := entry.descriptorRead 0
  have h1 := entry.descriptorRead 1
  have h3 := entry.descriptorRead 2
  change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at h0
  change s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true at h1
  change s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true at h3
  have pc0 : s.pc = base + BitVec.ofNat 64 0 := by
    change s.pc = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step0 := observeAt 0 (s := s) entry.loaded entry.running pc0 h0
  have event0 : observation s instructions[(↑(0 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 0 := by
    unfold observation
    rw [pc0]
    change (base + 0#64, some (s.readReg64 .x1 + 0#64, 8, false)) =
      (base + 0#64, some (s.readReg64 .x1, 8, false))
    simp only [BitVec.add_zero]
  rw [event0] at step0
  have pc1 : p1.pc = base + BitVec.ofNat 64 4 := by
    change s.pc + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step1 := observeAt 1 (s := p1) entry.loaded entry.running pc1 h1
  have event1 : observation p1 instructions[(↑(1 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 1 := by
    unfold observation
    rw [pc1]
    rfl
  rw [event1] at step1
  have pc2 : p2.pc = base + BitVec.ofNat 64 8 := by
    change s.pc + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step2 := observeAt 2 (s := p2) entry.loaded entry.running pc2 trivial
  have event2 : observation p2 instructions[(↑(2 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 2 := by
    unfold observation
    rw [pc2]
    rfl
  rw [event2] at step2
  have pc3 : p3.pc = base + BitVec.ofNat 64 12 := by
    change s.pc + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step3 := observeAt 3 (s := p3) entry.loaded entry.running pc3 h3
  have event3 : observation p3 instructions[(↑(3 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 3 := by
    unfold observation
    rw [pc3]
    rfl
  rw [event3] at step3
  have pc4 : p4.pc = base + BitVec.ofNat 64 16 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step4 := observeAt 4 (s := p4) entry.loaded entry.running pc4 trivial
  have event4 : observation p4 instructions[(↑(4 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 4 := by
    unfold observation
    rw [pc4]
    rfl
  rw [event4] at step4
  have pc5 : p5.pc = base + BitVec.ofNat 64 20 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step5 := observeAt 5 (s := p5) entry.loaded entry.running pc5 trivial
  have event5 : observation p5 instructions[(↑(5 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 5 := by
    unfold observation
    rw [pc5]
    rfl
  rw [event5] at step5
  have pc6 : p6.pc = base + BitVec.ofNat 64 24 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have indexed : (evalAddrMode p6 (.RegOffset .x0 x3 .UXTX 0)).1 =
      s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x1) := by
    simp only [evalAddrMode, extendVal, BitVec.shiftLeft_zero]
    rfl
  have step6 := observeAt 6 (s := p6) entry.loaded entry.running pc6 (by
      change s.mem.canRead (evalAddrMode p6 (.RegOffset .x0 x3 .UXTX 0)).1 8 = true
      rw [indexed, entry.descriptor0]
      exact headerRead)
  have event6 : observation p6 instructions[(↑(6 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 6 := by
    unfold observation
    rw [pc6]
    change (_, some ((evalAddrMode p6 (.RegOffset .x0 x3 .UXTX 0)).1, 8, false)) = _
    rw [indexed, entry.descriptor0]
    rfl
  rw [event6] at step6
  have pc7 : p7.pc = base + BitVec.ofNat 64 28 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step7 := observeAt 7 (s := p7) entry.loaded entry.running pc7 trivial
  have event7 : observation p7 instructions[(↑(7 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 7 := by
    unfold observation
    rw [pc7]
    rfl
  rw [event7] at step7
  have pc8 : p8.pc = base + BitVec.ofNat 64 32 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step8 := observeAt 8 (s := p8) entry.loaded entry.running pc8 (by
    change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true
    simpa only [BitVec.add_zero] using entry.outputWrite)
  have event8 : observation p8 instructions[(↑(8 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 8 := by
    unfold observation
    rw [pc8]
    change (_, some (s.readReg64 x2 + 0#64, 8, true)) = _
    rw [BitVec.add_zero]
    rfl
  rw [event8] at step8
  have pc9 : p9.pc = base + BitVec.ofNat 64 36 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step9 := observeAt 9 (s := p9) loaded entry.running pc9 trivial
  have event9 : observation p9 instructions[(↑(9 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 9 := by
    unfold observation
    rw [pc9]
    rfl
  rw [event9] at step9
  have pc10 : p10.pc = base + BitVec.ofNat 64 40 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc] <;> simp only [BitVec.add_assoc, BitVec.add_zero] <;> rfl
  have step10 := observeAt 10 (s := p10) loaded entry.running pc10 trivial
  have event10 : observation p10 instructions[(↑(10 : Fin 11) : Nat)] = eventAt base
      (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) 10 := by
    unfold observation
    rw [pc10]
    rfl
  rw [event10] at step10
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, written, rfl⟩
  change Retires base _ s p11
  exact .next step0 <| .next step1 <| .next step2 <| .next step3 <| .next step4 <| .next step5 <| .next step6 <| .next step7 <| .next step8 <| .next step9 <| .next step10 <| .done _

end Libp2p.Handle.ARM64
