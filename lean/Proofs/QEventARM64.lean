import Proofs.QEventARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.QEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 38000000

private theorem observeAt {base : Addr} {initial s t : State} {b : Reservation} (i : Fin 21)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val])
    (event : observe s instructions[i.val] = eventAt base initial b i.val)
    (transition : effect i s = t) :
    ObservedStep (program base) s t (eventAt base initial b i.val) := by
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

private theorem state_byte (s : State) (q : Reservation) (offset n : Nat)
    (fits : offset + n ≤ q.header.size.toNat) (i : Fin n) :
    Footprint s q (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem image_write {base : Addr} {s : State} {q : Reservation} (entry : Entry base s q)
    (m : Memory) (loaded : HasImage base m) (p v : Addr)
    (owns : (∃ off, p = stateAddr s off ∧ off + 8 ≤ q.header.size.toNat) ∨ p = outputAddr s) :
    HasImage base (m.write64 p v) := by
  apply image_transport loaded
  intro j
  apply write64_outside
  intro i hit
  rcases owns with ⟨off, rfl, fit⟩ | rfl
  · obtain ⟨n, bound, nth⟩ := state_byte s q off 8 fit i
    exact entry.stateCode ⟨n, bound⟩ j (nth.symm.trans hit.symm)
  · exact entry.outputCode i j hit.symm

private theorem writePerm (m : Memory) (p v a : Addr) :
    (m.write64 p v).canWrite a 8 = m.canWrite a 8 := by
  simp [Memory.canWrite, Memory.write64, write8_allPerm]

private theorem lastAddr (s : State) (q : Reservation) (layout : q.Layout) :
    (appendAddress s q + q.request.size) + (0#64 - 8#64) = stateAddr s q.last := by
  unfold appendAddress stateAddr
  rw [q.last_word layout]
  have negative : (0#64 - 8#64) = -(8#64) := by decide
  rw [negative, BitVec.add_assoc]
  rw [BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]

private theorem kindAddr (s : State) (q : Reservation) :
    appendAddress s q + 8#64 = stateAddr s (q.offset + 8) := by
  unfold appendAddress stateAddr
  rw [BitVec.ofNat_add, BitVec.add_assoc]

abbrev Clobbers (i : BitVec 5) : Prop := i ∈ [0#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]

def Exit (s f : State) (q : Reservation) : Prop :=
  f.readReg64 .x0 = status q ∧ f.pc = s.readReg64 .lr ∧ f.sp = s.sp ∧
  f.status = s.status ∧ f.trace = s.trace ∧ f.mem = referenceMemory s q ∧ ambient f = ambient s ∧
  ∀ i : BitVec 5, ¬ Clobbers i → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private structure Tail (s t : State) : Prop where
  stack : t.sp = s.sp
  live : t.status = s.status
  trace : t.trace = s.trace
  environment : ambient t = ambient s
  regs : ∀ i : BitVec 5, ¬ Clobbers i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private theorem preserved (s : State) (r : BitVec 5) (v : Addr) (i : BitVec 5) (other : i ≠ r) :
    (write s (.gpr r) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases zero : r = 31#5 <;> simp [write, State.advancePC, State.setPC, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, zero, other]

private theorem selfWrite (s : State) (r : BitVec 5) (v : Addr) (nz : r ≠ 31#5) :
    (write s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [write, State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read,
    RegFile.write, nz]

private theorem tailWrite {s t : State} (h : Tail s t) (r : BitVec 5) (v : Addr)
    (clobber : Clobbers r) : Tail s (write t (.gpr r) v) := by
  refine ⟨h.stack, h.live, h.trace, h.environment, ?_⟩
  intro i keep
  exact (preserved t r v i (fun hit => keep (hit.symm ▸ clobber))).trans (h.regs i keep)

private theorem tailCmp {s t : State} (h : Tail s t) (a b : Addr) : Tail s (cmp t a b) :=
  ⟨h.stack, h.live, h.trace, h.environment, h.regs⟩

private theorem tailPC {s t : State} (h : Tail s t) (pc : Addr) : Tail s (t.setPC pc) :=
  ⟨h.stack, h.live, h.trace, h.environment, h.regs⟩

private theorem tailStore {s t : State} (h : Tail s t) (p v : Addr) : Tail s (store t p v) :=
  ⟨h.stack, h.live, h.trace, h.environment, h.regs⟩

private theorem carry (q : Reservation) (layout : q.Layout) :
    (compareFlags (q.header.size - 24#64 - q.header.count) q.request.size).c = decide q.enough := by
  rw [compare_carry, q.room_toNat layout]
  rfl

theorem executes (base : Addr) (s : State) (q : Reservation) (entry : Entry base s q) :
    ∃ f, Retires (program base) (callTrace base s q) s f ∧ Exit s f q := by
  let a0 := s
  have frame0 : Tail s a0 := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have pc0 : a0.pc = base + 0#64 := by simpa using entry.pc
  have loaded0 : HasImage base a0.mem := entry.loaded
  have mem0 : a0.mem = s.mem := rfl
  have reg0_0 : a0.readReg64 .x0 = s.readReg64 .x0 := rfl
  have reg0_1 : a0.readReg64 x1 = inputAddr s := rfl
  have reg0_2 : a0.readReg64 x2 = outputAddr s := rfl
  let a1 := write a0 x9 (q.request.kind)
  have frame1 : Tail s a1 := tailWrite frame0 9#5 (q.request.kind) (by decide)
  have reg1_0 : a1.readReg64 .x0 = s.readReg64 .x0 := (preserved a0 9#5 (q.request.kind) 0#5 (by decide)).trans reg0_0
  have reg1_1 : a1.readReg64 x1 = inputAddr s := (preserved a0 9#5 (q.request.kind) 1#5 (by decide)).trans reg0_1
  have reg1_2 : a1.readReg64 x2 = outputAddr s := (preserved a0 9#5 (q.request.kind) 2#5 (by decide)).trans reg0_2
  have reg1_9 : a1.readReg64 x9 = q.request.kind := selfWrite a0 9#5 (q.request.kind) (by decide)
  have pc1 : a1.pc = base + 4#64 := by change a0.pc + 4#64 = _; rw [pc0, BitVec.add_assoc]; rfl
  have loaded1 : HasImage base a1.mem := loaded0
  have mem1 : a1.mem = s.mem := mem0
  have o0 := observeAt 0 (initial := s) (b := q) (s := a0) (t := a1)
    loaded0 (frame0.live.trans entry.running) pc0 (by change a0.mem.canRead (a0.readReg64 x1 + 0#64) 8 = true; rw [mem0, reg0_1, BitVec.add_zero]; exact entry.kindReadable)
    (by change (a0.pc, some (false, a0.readReg64 x1 + 0#64, 8)) = (base + 0#64, some (false, inputAddr s, 8)); simp only [pc0, reg0_1, BitVec.add_zero])
    (by change write a0 x9 (a0.mem.read64 (a0.readReg64 x1 + 0#64)) = _; rw [mem0, reg0_1, BitVec.add_zero]; exact congrArg (write a0 x9) entry.kindWord)
  let a2 := write a1 x10 (q.request.size)
  have frame2 : Tail s a2 := tailWrite frame1 10#5 (q.request.size) (by decide)
  have reg2_0 : a2.readReg64 .x0 = s.readReg64 .x0 := (preserved a1 10#5 (q.request.size) 0#5 (by decide)).trans reg1_0
  have reg2_2 : a2.readReg64 x2 = outputAddr s := (preserved a1 10#5 (q.request.size) 2#5 (by decide)).trans reg1_2
  have reg2_9 : a2.readReg64 x9 = q.request.kind := (preserved a1 10#5 (q.request.size) 9#5 (by decide)).trans reg1_9
  have reg2_10 : a2.readReg64 x10 = q.request.size := selfWrite a1 10#5 (q.request.size) (by decide)
  have pc2 : a2.pc = base + 8#64 := by change a1.pc + 4#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have loaded2 : HasImage base a2.mem := loaded1
  have mem2 : a2.mem = s.mem := mem1
  have o1 := observeAt 1 (initial := s) (b := q) (s := a1) (t := a2)
    loaded1 (frame1.live.trans entry.running) pc1 (by change a1.mem.canRead (a1.readReg64 x1 + 8#64) 8 = true; rw [mem1, reg1_1]; exact entry.requestReadable)
    (by change (a1.pc, some (false, a1.readReg64 x1 + 8#64, 8)) = _; rw [pc1, reg1_1] <;> rfl)
    (by change write a1 x10 (a1.mem.read64 (a1.readReg64 x1 + 8#64)) = _; rw [mem1, reg1_1]; exact congrArg (write a1 x10) entry.requestWord)
  clear_value a1
  let a3 := write a2 x11 (q.header.size)
  have frame3 : Tail s a3 := tailWrite frame2 11#5 (q.header.size) (by decide)
  have reg3_0 : a3.readReg64 .x0 = s.readReg64 .x0 := (preserved a2 11#5 (q.header.size) 0#5 (by decide)).trans reg2_0
  have reg3_2 : a3.readReg64 x2 = outputAddr s := (preserved a2 11#5 (q.header.size) 2#5 (by decide)).trans reg2_2
  have reg3_9 : a3.readReg64 x9 = q.request.kind := (preserved a2 11#5 (q.header.size) 9#5 (by decide)).trans reg2_9
  have reg3_10 : a3.readReg64 x10 = q.request.size := (preserved a2 11#5 (q.header.size) 10#5 (by decide)).trans reg2_10
  have reg3_11 : a3.readReg64 x11 = q.header.size := selfWrite a2 11#5 (q.header.size) (by decide)
  have pc3 : a3.pc = base + 12#64 := by change a2.pc + 4#64 = _; rw [pc2, BitVec.add_assoc]; rfl
  have loaded3 : HasImage base a3.mem := loaded2
  have mem3 : a3.mem = s.mem := mem2
  have o2 := observeAt 2 (initial := s) (b := q) (s := a2) (t := a3)
    loaded2 (frame2.live.trans entry.running) pc2 (by change a2.mem.canRead (a2.readReg64 .x0 + 0#64) 8 = true; rw [mem2, reg2_0]; exact entry.sizeReadable)
    (by change (a2.pc, some (false, a2.readReg64 .x0 + 0#64, 8)) = _; rw [pc2, reg2_0] <;> rfl)
    (by change write a2 x11 (a2.mem.read64 (a2.readReg64 .x0 + 0#64)) = _; rw [mem2, reg2_0]; exact congrArg (write a2 x11) entry.sizeWord)
  clear_value a2
  let a4 := write a3 x12 (q.header.count)
  have frame4 : Tail s a4 := tailWrite frame3 12#5 (q.header.count) (by decide)
  have reg4_0 : a4.readReg64 .x0 = s.readReg64 .x0 := (preserved a3 12#5 (q.header.count) 0#5 (by decide)).trans reg3_0
  have reg4_2 : a4.readReg64 x2 = outputAddr s := (preserved a3 12#5 (q.header.count) 2#5 (by decide)).trans reg3_2
  have reg4_9 : a4.readReg64 x9 = q.request.kind := (preserved a3 12#5 (q.header.count) 9#5 (by decide)).trans reg3_9
  have reg4_10 : a4.readReg64 x10 = q.request.size := (preserved a3 12#5 (q.header.count) 10#5 (by decide)).trans reg3_10
  have reg4_11 : a4.readReg64 x11 = q.header.size := (preserved a3 12#5 (q.header.count) 11#5 (by decide)).trans reg3_11
  have reg4_12 : a4.readReg64 x12 = q.header.count := selfWrite a3 12#5 (q.header.count) (by decide)
  have pc4 : a4.pc = base + 16#64 := by change a3.pc + 4#64 = _; rw [pc3, BitVec.add_assoc]; rfl
  have loaded4 : HasImage base a4.mem := loaded3
  have mem4 : a4.mem = s.mem := mem3
  have o3 := observeAt 3 (initial := s) (b := q) (s := a3) (t := a4)
    loaded3 (frame3.live.trans entry.running) pc3 (by change a3.mem.canRead (a3.readReg64 .x0 + 16#64) 8 = true; rw [mem3, reg3_0]; exact entry.countReadable)
    (by change (a3.pc, some (false, a3.readReg64 .x0 + 16#64, 8)) = _; rw [pc3, reg3_0] <;> rfl)
    (by change write a3 x12 (a3.mem.read64 (a3.readReg64 .x0 + 16#64)) = _; rw [mem3, reg3_0]; exact congrArg (write a3 x12) entry.countWord)
  clear_value a3
  let a5 := write a4 x11 (q.header.size - 24#64)
  have frame5 : Tail s a5 := tailWrite frame4 11#5 (q.header.size - 24#64) (by decide)
  have reg5_0 : a5.readReg64 .x0 = s.readReg64 .x0 := (preserved a4 11#5 (q.header.size - 24#64) 0#5 (by decide)).trans reg4_0
  have reg5_2 : a5.readReg64 x2 = outputAddr s := (preserved a4 11#5 (q.header.size - 24#64) 2#5 (by decide)).trans reg4_2
  have reg5_9 : a5.readReg64 x9 = q.request.kind := (preserved a4 11#5 (q.header.size - 24#64) 9#5 (by decide)).trans reg4_9
  have reg5_10 : a5.readReg64 x10 = q.request.size := (preserved a4 11#5 (q.header.size - 24#64) 10#5 (by decide)).trans reg4_10
  have reg5_11 : a5.readReg64 x11 = q.header.size - 24#64 := selfWrite a4 11#5 (q.header.size - 24#64) (by decide)
  have reg5_12 : a5.readReg64 x12 = q.header.count := (preserved a4 11#5 (q.header.size - 24#64) 12#5 (by decide)).trans reg4_12
  have pc5 : a5.pc = base + 20#64 := by change a4.pc + 4#64 = _; rw [pc4, BitVec.add_assoc]; rfl
  have loaded5 : HasImage base a5.mem := loaded4
  have mem5 : a5.mem = s.mem := mem4
  have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a5)
    loaded4 (frame4.live.trans entry.running) pc4 trivial
    (by change (a4.pc, none) = _; rw [pc4] <;> rfl)
    (by change write a4 x11 (a4.readReg64 x11 - 24#64) = _; rw [reg4_11] <;> rfl)
  clear_value a4
  let a6 := write a5 x11 (q.header.size - 24#64 - q.header.count)
  have frame6 : Tail s a6 := tailWrite frame5 11#5 (q.header.size - 24#64 - q.header.count) (by decide)
  have reg6_0 : a6.readReg64 .x0 = s.readReg64 .x0 := (preserved a5 11#5 (q.header.size - 24#64 - q.header.count) 0#5 (by decide)).trans reg5_0
  have reg6_2 : a6.readReg64 x2 = outputAddr s := (preserved a5 11#5 (q.header.size - 24#64 - q.header.count) 2#5 (by decide)).trans reg5_2
  have reg6_9 : a6.readReg64 x9 = q.request.kind := (preserved a5 11#5 (q.header.size - 24#64 - q.header.count) 9#5 (by decide)).trans reg5_9
  have reg6_10 : a6.readReg64 x10 = q.request.size := (preserved a5 11#5 (q.header.size - 24#64 - q.header.count) 10#5 (by decide)).trans reg5_10
  have reg6_11 : a6.readReg64 x11 = q.header.size - 24#64 - q.header.count := selfWrite a5 11#5 (q.header.size - 24#64 - q.header.count) (by decide)
  have reg6_12 : a6.readReg64 x12 = q.header.count := (preserved a5 11#5 (q.header.size - 24#64 - q.header.count) 12#5 (by decide)).trans reg5_12
  have pc6 : a6.pc = base + 24#64 := by change a5.pc + 4#64 = _; rw [pc5, BitVec.add_assoc]; rfl
  have loaded6 : HasImage base a6.mem := loaded5
  have mem6 : a6.mem = s.mem := mem5
  have o5 := observeAt 5 (initial := s) (b := q) (s := a5) (t := a6)
    loaded5 (frame5.live.trans entry.running) pc5 trivial
    (by change (a5.pc, none) = _; rw [pc5] <;> rfl)
    (by change write a5 x11 (a5.readReg64 x11 - a5.readReg64 x12) = _; rw [reg5_11, reg5_12] <;> rfl)
  clear_value a5
  let a7 := cmp a6 (q.header.size - 24#64 - q.header.count) q.request.size
  have frame7 : Tail s a7 := tailCmp frame6 (q.header.size - 24#64 - q.header.count) q.request.size
  have reg7_0 : a7.readReg64 .x0 = s.readReg64 .x0 := reg6_0
  have reg7_2 : a7.readReg64 x2 = outputAddr s := reg6_2
  have reg7_9 : a7.readReg64 x9 = q.request.kind := reg6_9
  have reg7_10 : a7.readReg64 x10 = q.request.size := reg6_10
  have reg7_12 : a7.readReg64 x12 = q.header.count := reg6_12
  have pc7 : a7.pc = base + 28#64 := by change a6.pc + 4#64 = _; rw [pc6, BitVec.add_assoc]; rfl
  have loaded7 : HasImage base a7.mem := loaded6
  have mem7 : a7.mem = s.mem := mem6
  have flags7 : a7.pstate = compareFlags (q.header.size - 24#64 - q.header.count) q.request.size := rfl
  have o6 := observeAt 6 (initial := s) (b := q) (s := a6) (t := a7)
    loaded6 (frame6.live.trans entry.running) pc6 trivial
    (by change (a6.pc, none) = _; rw [pc6] <;> rfl)
    (by change cmp a6 (a6.readReg64 x11) (a6.readReg64 x10) = _; rw [reg6_11, reg6_10])
  clear_value a6
  by_cases enough : q.enough
  · have passage : a7.pstate.c = true := by
      rw [flags7, carry q entry.layout, decide_eq_true_eq]; exact enough
    let a8 := a7.advancePC
    have frame8 : Tail s a8 := tailPC frame7 _
    have reg8_0 : a8.readReg64 .x0 = s.readReg64 .x0 := reg7_0
    have reg8_2 : a8.readReg64 x2 = outputAddr s := reg7_2
    have reg8_9 : a8.readReg64 x9 = q.request.kind := reg7_9
    have reg8_10 : a8.readReg64 x10 = q.request.size := reg7_10
    have reg8_12 : a8.readReg64 x12 = q.header.count := reg7_12
    have pc8 : a8.pc = base + 32#64 := by change a7.pc + 4#64 = _; rw [pc7, BitVec.add_assoc]; rfl
    have loaded8 : HasImage base a8.mem := loaded7
    have mem8 : a8.mem = s.mem := mem7
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a8)
      loaded7 (frame7.live.trans entry.running) pc7 trivial
      (by change (a7.pc, none) = _; rw [pc7] <;> rfl)
      (by change branch a7 (!a7.pstate.c) 48 = _; rw [passage] <;> rfl)
    have countFit : 16 + 8 ≤ q.header.size.toNat := by
      have h := entry.layout.1.2.1; unfold QRoom.headerBytes at h; omega
    have ⟨_, _, _, _, _, lastFit, sizeFit, kindFit⟩ := q.bounds entry.layout enough
    clear_value a7
    let a9 := write a8 x13 (BitVec.ofNat 64 q.offset)
    have frame9 : Tail s a9 := tailWrite frame8 13#5 (BitVec.ofNat 64 q.offset) (by decide)
    have reg9_0 : a9.readReg64 .x0 = s.readReg64 .x0 := (preserved a8 13#5 (BitVec.ofNat 64 q.offset) 0#5 (by decide)).trans reg8_0
    have reg9_2 : a9.readReg64 x2 = outputAddr s := (preserved a8 13#5 (BitVec.ofNat 64 q.offset) 2#5 (by decide)).trans reg8_2
    have reg9_9 : a9.readReg64 x9 = q.request.kind := (preserved a8 13#5 (BitVec.ofNat 64 q.offset) 9#5 (by decide)).trans reg8_9
    have reg9_10 : a9.readReg64 x10 = q.request.size := (preserved a8 13#5 (BitVec.ofNat 64 q.offset) 10#5 (by decide)).trans reg8_10
    have reg9_12 : a9.readReg64 x12 = q.header.count := (preserved a8 13#5 (BitVec.ofNat 64 q.offset) 12#5 (by decide)).trans reg8_12
    have reg9_13 : a9.readReg64 x13 = BitVec.ofNat 64 q.offset := selfWrite a8 13#5 (BitVec.ofNat 64 q.offset) (by decide)
    have pc9 : a9.pc = base + 36#64 := by change a8.pc + 4#64 = _; rw [pc8, BitVec.add_assoc]; rfl
    have loaded9 : HasImage base a9.mem := loaded8
    have mem9 : a9.mem = s.mem := mem8
    have o8 := observeAt 8 (initial := s) (b := q) (s := a8) (t := a9)
      loaded8 (frame8.live.trans entry.running) pc8 trivial
      (by change (a8.pc, none) = _; rw [pc8] <;> rfl)
      (by change write a8 x13 (a8.readReg64 x12 + 24#64) = _; rw [reg8_12, ← q.offset_word] <;> rfl)
    clear_value a8
    let a10 := write a9 x14 (appendAddress s q)
    have frame10 : Tail s a10 := tailWrite frame9 14#5 (appendAddress s q) (by decide)
    have reg10_0 : a10.readReg64 .x0 = s.readReg64 .x0 := (preserved a9 14#5 (appendAddress s q) 0#5 (by decide)).trans reg9_0
    have reg10_2 : a10.readReg64 x2 = outputAddr s := (preserved a9 14#5 (appendAddress s q) 2#5 (by decide)).trans reg9_2
    have reg10_9 : a10.readReg64 x9 = q.request.kind := (preserved a9 14#5 (appendAddress s q) 9#5 (by decide)).trans reg9_9
    have reg10_10 : a10.readReg64 x10 = q.request.size := (preserved a9 14#5 (appendAddress s q) 10#5 (by decide)).trans reg9_10
    have reg10_12 : a10.readReg64 x12 = q.header.count := (preserved a9 14#5 (appendAddress s q) 12#5 (by decide)).trans reg9_12
    have reg10_13 : a10.readReg64 x13 = BitVec.ofNat 64 q.offset := (preserved a9 14#5 (appendAddress s q) 13#5 (by decide)).trans reg9_13
    have reg10_14 : a10.readReg64 x14 = appendAddress s q := selfWrite a9 14#5 (appendAddress s q) (by decide)
    have pc10 : a10.pc = base + 40#64 := by change a9.pc + 4#64 = _; rw [pc9, BitVec.add_assoc]; rfl
    have loaded10 : HasImage base a10.mem := loaded9
    have mem10 : a10.mem = s.mem := mem9
    have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a10)
      loaded9 (frame9.live.trans entry.running) pc9 trivial
      (by change (a9.pc, none) = _; rw [pc9] <;> rfl)
      (by change write a9 x14 (a9.readReg64 .x0 + a9.readReg64 x13) = _; rw [reg9_0, reg9_13] <;> rfl)
    clear_value a9
    let a11 := write a10 x12 (BitVec.ofNat 64 q.newCount)
    have frame11 : Tail s a11 := tailWrite frame10 12#5 (BitVec.ofNat 64 q.newCount) (by decide)
    have reg11_0 : a11.readReg64 .x0 = s.readReg64 .x0 := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 0#5 (by decide)).trans reg10_0
    have reg11_2 : a11.readReg64 x2 = outputAddr s := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 2#5 (by decide)).trans reg10_2
    have reg11_9 : a11.readReg64 x9 = q.request.kind := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 9#5 (by decide)).trans reg10_9
    have reg11_10 : a11.readReg64 x10 = q.request.size := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 10#5 (by decide)).trans reg10_10
    have reg11_12 : a11.readReg64 x12 = BitVec.ofNat 64 q.newCount := selfWrite a10 12#5 (BitVec.ofNat 64 q.newCount) (by decide)
    have reg11_13 : a11.readReg64 x13 = BitVec.ofNat 64 q.offset := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 13#5 (by decide)).trans reg10_13
    have reg11_14 : a11.readReg64 x14 = appendAddress s q := (preserved a10 12#5 (BitVec.ofNat 64 q.newCount) 14#5 (by decide)).trans reg10_14
    have pc11 : a11.pc = base + 44#64 := by change a10.pc + 4#64 = _; rw [pc10, BitVec.add_assoc]; rfl
    have loaded11 : HasImage base a11.mem := loaded10
    have mem11 : a11.mem = s.mem := mem10
    have o10 := observeAt 10 (initial := s) (b := q) (s := a10) (t := a11)
      loaded10 (frame10.live.trans entry.running) pc10 trivial
      (by change (a10.pc, none) = _; rw [pc10] <;> rfl)
      (by change write a10 x12 (a10.readReg64 x12 + a10.readReg64 x10) = _; rw [reg10_12, reg10_10, ← q.count_word] <;> rfl)
    clear_value a10
    let a12 := store a11 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)
    have frame12 : Tail s a12 := tailStore frame11 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)
    have reg12_2 : a12.readReg64 x2 = outputAddr s := reg11_2
    have reg12_9 : a12.readReg64 x9 = q.request.kind := reg11_9
    have reg12_10 : a12.readReg64 x10 = q.request.size := reg11_10
    have reg12_13 : a12.readReg64 x13 = BitVec.ofNat 64 q.offset := reg11_13
    have reg12_14 : a12.readReg64 x14 = appendAddress s q := reg11_14
    have pc12 : a12.pc = base + 48#64 := by change a11.pc + 4#64 = _; rw [pc11, BitVec.add_assoc]; rfl
    have loaded12 : HasImage base a12.mem := image_write entry a11.mem loaded11 (stateAddr s 16) (BitVec.ofNat 64 q.newCount) (.inl ⟨16, rfl, countFit⟩)
    have mem12 : a12.mem = (s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount) := by change a11.mem.write64 _ _ = _; rw [mem11]
    have o11 := observeAt 11 (initial := s) (b := q) (s := a11) (t := a12)
      loaded11 (frame11.live.trans entry.running) pc11 (by change a11.mem.canWrite (a11.readReg64 .x0 + 16#64) 8 = true; rw [reg11_0, mem11]; exact entry.countWritable enough)
      (by change (a11.pc, some (true, a11.readReg64 .x0 + 16#64, 8)) = _; rw [pc11, reg11_0] <;> rfl)
      (by change store a11 (a11.readReg64 .x0 + 16#64) (a11.readReg64 x12) = _; rw [reg11_0, reg11_12] <;> rfl)
    clear_value a11
    let a13 := write a12 x15 (appendAddress s q + q.request.size)
    have frame13 : Tail s a13 := tailWrite frame12 15#5 (appendAddress s q + q.request.size) (by decide)
    have reg13_2 : a13.readReg64 x2 = outputAddr s := (preserved a12 15#5 (appendAddress s q + q.request.size) 2#5 (by decide)).trans reg12_2
    have reg13_9 : a13.readReg64 x9 = q.request.kind := (preserved a12 15#5 (appendAddress s q + q.request.size) 9#5 (by decide)).trans reg12_9
    have reg13_10 : a13.readReg64 x10 = q.request.size := (preserved a12 15#5 (appendAddress s q + q.request.size) 10#5 (by decide)).trans reg12_10
    have reg13_13 : a13.readReg64 x13 = BitVec.ofNat 64 q.offset := (preserved a12 15#5 (appendAddress s q + q.request.size) 13#5 (by decide)).trans reg12_13
    have reg13_14 : a13.readReg64 x14 = appendAddress s q := (preserved a12 15#5 (appendAddress s q + q.request.size) 14#5 (by decide)).trans reg12_14
    have reg13_15 : a13.readReg64 x15 = appendAddress s q + q.request.size := selfWrite a12 15#5 (appendAddress s q + q.request.size) (by decide)
    have pc13 : a13.pc = base + 52#64 := by change a12.pc + 4#64 = _; rw [pc12, BitVec.add_assoc]; rfl
    have loaded13 : HasImage base a13.mem := loaded12
    have mem13 : a13.mem = (s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount) := mem12
    have o12 := observeAt 12 (initial := s) (b := q) (s := a12) (t := a13)
      loaded12 (frame12.live.trans entry.running) pc12 trivial
      (by change (a12.pc, none) = _; rw [pc12] <;> rfl)
      (by change write a12 x15 (a12.readReg64 x14 + a12.readReg64 x10) = _; rw [reg12_14, reg12_10] <;> rfl)
    clear_value a12
    let a14 := store a13 (stateAddr s q.last) (0#64)
    have frame14 : Tail s a14 := tailStore frame13 (stateAddr s q.last) (0#64)
    have reg14_2 : a14.readReg64 x2 = outputAddr s := reg13_2
    have reg14_9 : a14.readReg64 x9 = q.request.kind := reg13_9
    have reg14_10 : a14.readReg64 x10 = q.request.size := reg13_10
    have reg14_13 : a14.readReg64 x13 = BitVec.ofNat 64 q.offset := reg13_13
    have reg14_14 : a14.readReg64 x14 = appendAddress s q := reg13_14
    have pc14 : a14.pc = base + 56#64 := by change a13.pc + 4#64 = _; rw [pc13, BitVec.add_assoc]; rfl
    have loaded14 : HasImage base a14.mem := image_write entry a13.mem loaded13 (stateAddr s q.last) (0#64) (.inl ⟨q.last, rfl, lastFit⟩)
    have mem14 : a14.mem = ((s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).write64 (stateAddr s q.last) (0#64) := by change a13.mem.write64 _ _ = _; rw [mem13]
    have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a14)
      loaded13 (frame13.live.trans entry.running) pc13 (by change a13.mem.canWrite (a13.readReg64 x15 + (0#64 - 8#64)) 8 = true; rw [reg13_15, lastAddr s q entry.layout, mem13]; simp only [writePerm]; exact entry.lastWritable enough)
      (by change (a13.pc, some (true, a13.readReg64 x15 + (0#64 - 8#64), 8)) = _; rw [pc13, reg13_15, lastAddr s q entry.layout] <;> rfl)
      (by change store a13 (a13.readReg64 x15 + (0#64 - 8#64)) (0#64) = _; rw [reg13_15, lastAddr s q entry.layout] <;> rfl)
    clear_value a13
    let a15 := store a14 (appendAddress s q) (q.request.size)
    have frame15 : Tail s a15 := tailStore frame14 (appendAddress s q) (q.request.size)
    have reg15_2 : a15.readReg64 x2 = outputAddr s := reg14_2
    have reg15_9 : a15.readReg64 x9 = q.request.kind := reg14_9
    have reg15_13 : a15.readReg64 x13 = BitVec.ofNat 64 q.offset := reg14_13
    have reg15_14 : a15.readReg64 x14 = appendAddress s q := reg14_14
    have pc15 : a15.pc = base + 60#64 := by change a14.pc + 4#64 = _; rw [pc14, BitVec.add_assoc]; rfl
    have loaded15 : HasImage base a15.mem := image_write entry a14.mem loaded14 (appendAddress s q) (q.request.size) (.inl ⟨q.offset, rfl, sizeFit⟩)
    have mem15 : a15.mem = (((s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).write64 (stateAddr s q.last) (0#64)).write64 (appendAddress s q) (q.request.size) := by change a14.mem.write64 _ _ = _; rw [mem14]
    have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a15)
      loaded14 (frame14.live.trans entry.running) pc14 (by change a14.mem.canWrite (a14.readReg64 x14 + 0#64) 8 = true; rw [reg14_14, BitVec.add_zero, mem14]; simp only [writePerm]; exact entry.headerSizeWritable enough)
      (by change (a14.pc, some (true, a14.readReg64 x14 + 0#64, 8)) = _; rw [pc14, reg14_14, BitVec.add_zero] <;> rfl)
      (by change store a14 (a14.readReg64 x14 + 0#64) (a14.readReg64 x10) = _; rw [reg14_14, reg14_10, BitVec.add_zero] <;> rfl)
    clear_value a14
    let a16 := store a15 (stateAddr s (q.offset + 8)) (q.request.kind)
    have frame16 : Tail s a16 := tailStore frame15 (stateAddr s (q.offset + 8)) (q.request.kind)
    have reg16_2 : a16.readReg64 x2 = outputAddr s := reg15_2
    have reg16_13 : a16.readReg64 x13 = BitVec.ofNat 64 q.offset := reg15_13
    have pc16 : a16.pc = base + 64#64 := by change a15.pc + 4#64 = _; rw [pc15, BitVec.add_assoc]; rfl
    have loaded16 : HasImage base a16.mem := image_write entry a15.mem loaded15 (stateAddr s (q.offset + 8)) (q.request.kind) (.inl ⟨q.offset + 8, rfl, kindFit⟩)
    have mem16 : a16.mem = ((((s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).write64 (stateAddr s q.last) (0#64)).write64 (appendAddress s q) (q.request.size)).write64 (stateAddr s (q.offset + 8)) (q.request.kind) := by change a15.mem.write64 _ _ = _; rw [mem15]
    have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a16)
      loaded15 (frame15.live.trans entry.running) pc15 (by change a15.mem.canWrite (a15.readReg64 x14 + 8#64) 8 = true; rw [reg15_14, kindAddr s q, mem15]; simp only [writePerm]; exact entry.headerKindWritable enough)
      (by change (a15.pc, some (true, a15.readReg64 x14 + 8#64, 8)) = _; rw [pc15, reg15_14, kindAddr s q] <;> rfl)
      (by change store a15 (a15.readReg64 x14 + 8#64) (a15.readReg64 x9) = _; rw [reg15_14, reg15_9, kindAddr s q] <;> rfl)
    clear_value a15
    let a17 := store a16 (outputAddr s) (BitVec.ofNat 64 q.offset)
    have frame17 : Tail s a17 := tailStore frame16 (outputAddr s) (BitVec.ofNat 64 q.offset)
    have pc17 : a17.pc = base + 68#64 := by change a16.pc + 4#64 = _; rw [pc16, BitVec.add_assoc]; rfl
    have loaded17 : HasImage base a17.mem := image_write entry a16.mem loaded16 (outputAddr s) (BitVec.ofNat 64 q.offset) (.inr rfl)
    have mem17 : a17.mem = (((((s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).write64 (stateAddr s q.last) (0#64)).write64 (appendAddress s q) (q.request.size)).write64 (stateAddr s (q.offset + 8)) (q.request.kind)).write64 (outputAddr s) (BitVec.ofNat 64 q.offset) := by change a16.mem.write64 _ _ = _; rw [mem16]
    have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
      loaded16 (frame16.live.trans entry.running) pc16 (by change a16.mem.canWrite (a16.readReg64 x2 + 0#64) 8 = true; rw [reg16_2, BitVec.add_zero, mem16]; simp only [writePerm]; exact entry.outputWritable enough)
      (by change (a16.pc, some (true, a16.readReg64 x2 + 0#64, 8)) = _; rw [pc16, reg16_2, BitVec.add_zero] <;> rfl)
      (by change store a16 (a16.readReg64 x2 + 0#64) (a16.readReg64 x13) = _; rw [reg16_2, reg16_13, BitVec.add_zero] <;> rfl)
    clear_value a16
    let a18 := write a17 .x0 (0#64)
    have frame18 : Tail s a18 := tailWrite frame17 0#5 (0#64) (by decide)
    have reg18_0 : a18.readReg64 .x0 = 0#64 := selfWrite a17 0#5 (0#64) (by decide)
    have pc18 : a18.pc = base + 72#64 := by change a17.pc + 4#64 = _; rw [pc17, BitVec.add_assoc]; rfl
    have loaded18 : HasImage base a18.mem := loaded17
    have mem18 : a18.mem = (((((s.mem).write64 (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).write64 (stateAddr s q.last) (0#64)).write64 (appendAddress s q) (q.request.size)).write64 (stateAddr s (q.offset + 8)) (q.request.kind)).write64 (outputAddr s) (BitVec.ofNat 64 q.offset) := mem17
    have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
      loaded17 (frame17.live.trans entry.running) pc17 trivial
      (by change (a17.pc, none) = _; rw [pc17] <;> rfl)
      rfl
    clear_value a17
    let a19 := a18.setPC (s.readReg64 .lr)
    have frame19 : Tail s a19 := tailPC frame18 _
    have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
      loaded18 (frame18.live.trans entry.running) pc18 trivial
      (by change (a18.pc, none) = _; rw [pc18] <;> rfl)
      (by change a18.setPC (a18.readReg64 .lr) = _; rw [frame18.regs 30#5 (by decide)])
    refine ⟨a19, ?_, ?_⟩
    · unfold callTrace path
      rw [if_pos enough]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.done a19)))))))))))))))))))
    · refine ⟨?_, rfl, frame19.stack, frame19.live, frame19.trace, ?_, frame19.environment, frame19.regs⟩
      · simpa only [status, if_pos enough] using reg18_0
      · simpa only [referenceMemory, reference, if_pos enough, applyChange, appendAddress] using mem18
  · have passage : a7.pstate.c = false := by
      rw [flags7, carry q entry.layout, decide_eq_false_iff_not]; exact enough
    let a19 := a7.setPC (a7.pc + 48#64)
    have frame19 : Tail s a19 := tailPC frame7 _
    have pc19 : a19.pc = base + 76#64 := by change a7.pc + 48#64 = _; rw [pc7, BitVec.add_assoc]; rfl
    have loaded19 : HasImage base a19.mem := loaded7
    have mem19 : a19.mem = s.mem := mem7
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a19)
      loaded7 (frame7.live.trans entry.running) pc7 trivial
      (by change (a7.pc, none) = _; rw [pc7] <;> rfl)
      (by change branch a7 (!a7.pstate.c) 48 = _; rw [passage] <;> rfl)
    clear_value a7
    let a20 := write a19 .x0 (1#64)
    have frame20 : Tail s a20 := tailWrite frame19 0#5 (1#64) (by decide)
    have reg20_0 : a20.readReg64 .x0 = 1#64 := selfWrite a19 0#5 (1#64) (by decide)
    have pc20 : a20.pc = base + 80#64 := by change a19.pc + 4#64 = _; rw [pc19, BitVec.add_assoc]; rfl
    have loaded20 : HasImage base a20.mem := loaded19
    have mem20 : a20.mem = s.mem := mem19
    have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
      loaded19 (frame19.live.trans entry.running) pc19 trivial
      (by change (a19.pc, none) = _; rw [pc19] <;> rfl)
      rfl
    clear_value a19
    let a21 := a20.setPC (s.readReg64 .lr)
    have frame21 : Tail s a21 := tailPC frame20 _
    have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
      loaded20 (frame20.live.trans entry.running) pc20 trivial
      (by change (a20.pc, none) = _; rw [pc20] <;> rfl)
      (by change a20.setPC (a20.readReg64 .lr) = _; rw [frame20.regs 30#5 (by decide)])
    refine ⟨a21, ?_, ?_⟩
    · unfold callTrace path
      rw [if_neg enough]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o19 (.next o20 (.done a21))))))))))
    · refine ⟨?_, rfl, frame21.stack, frame21.live, frame21.trace, ?_, frame21.environment, frame21.regs⟩
      · simpa only [status, if_neg enough] using reg20_0
      · simpa only [referenceMemory, reference, if_neg enough, applyChange, appendAddress] using mem20

end Libp2p.QEvent.ARM64
