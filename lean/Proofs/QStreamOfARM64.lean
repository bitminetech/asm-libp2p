import Proofs.QStreamOfARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.QStreamOf.ARM64
open Arm64
open QStreamBind (stateStartField stateCountField mapField)
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 38000000

private theorem observeAt {base : Addr} {initial s t : State} {b : Lookup} (i : Fin 23)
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

private theorem output_image {base : Addr} {s : State} {q : Lookup}
    (entry : Entry base s q) (value : Addr) :
    HasImage base (s.mem.write64 (outputAddr s) value) := by
  apply image_transport entry.loaded
  intro i
  exact write64_outside _ _ _ _ (fun k hit => entry.outputCode k i hit.symm)

private theorem upper_branch {a b : Addr} {bound : Prop} (equiv : a.toNat < b.toNat ↔ bound)
    (taken : ¬ bound) : (compareFlags a b).c = true := by
  rw [compare_carry, decide_eq_true_eq]
  exact Nat.le_of_not_gt (fun h => taken (equiv.mp h))

private theorem lower_branch {a b : Addr} {bound : Prop} (equiv : a.toNat < b.toNat ↔ bound)
    (taken : bound) : (compareFlags a b).c = false := by
  rw [compare_carry, decide_eq_false_iff_not]
  have lower := equiv.mpr taken
  omega

private theorem field_address (s : State) (slot field : Nat) :
    stateAddr s slot + BitVec.ofNat 64 field = stateAddr s (slot + field) := by
  rw [stateAddr, stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem regWord (v : BitVec 32) : lowWord (v.setWidth 64) = v.setWidth 64 := by
  unfold lowWord
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem zeroWord (v : BitVec 32) : (v.setWidth 64 == 0#64) = (v == 0#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    have compressed := congrArg (BitVec.setWidth 32) same
    rwa [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at compressed
  · intro h
    rw [h]
    rfl

def Exit (initial final : State) (value : Addr) : Prop :=
  final.readReg64 .x0 = 0 ∧ final.pc = initial.readReg64 .lr ∧ final.sp = initial.sp ∧
  final.status = initial.status ∧ final.trace = initial.trace ∧
  final.mem = initial.mem.write64 (outputAddr initial) value ∧
  ambient final = ambient initial ∧
  ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
    final.readReg64 (.gpr i) = initial.readReg64 (.gpr i)

private structure Tail (initial before : State) : Prop where
  output : before.readReg64 x2 = outputAddr initial
  link : before.readReg64 .lr = initial.readReg64 .lr
  stack : before.sp = initial.sp
  running : before.status = initial.status
  trace : before.trace = initial.trace
  memory : before.mem = initial.mem
  environment : ambient before = ambient initial
  regs : ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
    before.readReg64 (.gpr i) = initial.readReg64 (.gpr i)

private theorem preserved (s : State) (r : BitVec 5) (v : Addr) (i : BitVec 5) (other : i ≠ r) :
    (write s (.gpr r) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases zero : r = 31#5 <;> simp [write, State.advancePC, State.setPC, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, zero, other]

private theorem agrees {s t : State} (h : Tail s t) :
    Tail s (write t x3 0) := by
  refine ⟨h.output, h.link, h.stack, h.running, h.trace, h.memory, h.environment, ?_⟩
  intro r keep
  have other : r ≠ 3#5 := fun hit => keep (by simp [hit])
  exact (preserved t 3#5 0 r other).trans (h.regs r keep)


private theorem finish {base : Addr} {s t : State} {q : Lookup} (entry : Entry base s q)
    (frame : Tail s t) (pc20 : t.pc = base + 80#64) (value : Addr)
    (word : t.readReg64 x3 = value) :
    ∃ f, Retires (program base) ([20, 21, 22].map (eventAt base s q)) t f ∧ Exit s f value := by
  let stored := store t (outputAddr s) value
  let status := write stored .x0 0
  let final := status.setPC (s.readReg64 .lr)
  have pc21 : stored.pc = base + 84#64 := by
    change t.pc + 4#64 = _
    rw [pc20, BitVec.add_assoc]
    rfl
  have pc22 : status.pc = base + 88#64 := by
    change stored.pc + 4#64 = _
    rw [pc21, BitVec.add_assoc]
    rfl
  have wrote : stored.mem = s.mem.write64 (outputAddr s) value := by
    change t.mem.write64 _ _ = _
    rw [frame.memory]
  have loadedT : HasImage base t.mem := frame.memory.symm ▸ entry.loaded
  have loadedS : HasImage base stored.mem := wrote.symm ▸ output_image entry value
  have running : t.status = .Running := frame.running.trans entry.running
  have o20 := observeAt 20 (initial := s) (b := q) (s := t) (t := stored) loadedT running pc20
    (by
      change t.mem.canWrite (t.readReg64 x2 + 0#64) 8 = true
      rw [BitVec.add_zero, frame.output, frame.memory]
      exact entry.outputWritable)
    (by
      change (t.pc, some (true, t.readReg64 x2 + 0#64, 8)) = _
      rw [pc20, BitVec.add_zero, frame.output]
      rfl)
    (by change store t (t.readReg64 x2 + 0#64) (t.readReg64 x3) = _; rw [BitVec.add_zero, frame.output, word])
  have o21 := observeAt 21 (initial := s) (b := q) (s := stored) (t := status) loadedS running pc21 trivial
    (by change (stored.pc, none) = _; rw [pc21]; rfl) rfl
  have o22 := observeAt 22 (initial := s) (b := q) (s := status) (t := final) loadedS running pc22 trivial
    (by change (status.pc, none) = _; rw [pc22]; rfl)
    (by change status.setPC (t.readReg64 .lr) = _; rw [frame.link])
  refine ⟨final, .next o20 (.next o21 (.next o22 (.done _))), rfl, rfl,
    frame.stack, frame.running, frame.trace, wrote, frame.environment, ?_⟩
  intro r keep
  have other : r ≠ 0#5 := fun hit => keep (by simp [hit])
  change (write stored .x0 0).readReg64 (.gpr r) = _
  exact (preserved stored 0#5 0 r other).trans (frame.regs r keep)


private theorem miss {base : Addr} {s t : State} {q : Lookup} (entry : Entry base s q)
    (frame : Tail s t) (pc19 : t.pc = base + 76#64) :
    ∃ f, Retires (program base) ([19, 20, 21, 22].map (eventAt base s q)) t f ∧ Exit s f 0 := by
  let cleared := write t x3 0
  have next : cleared.pc = base + 80#64 := by
    change t.pc + 4#64 = _
    rw [pc19, BitVec.add_assoc]
    rfl
  have loaded : HasImage base t.mem := frame.memory.symm ▸ entry.loaded
  have prior := observeAt 19 (initial := s) (b := q) (s := t) (t := cleared) loaded (frame.running.trans entry.running)
    pc19 trivial (by change (t.pc, none) = _; rw [pc19]; rfl) rfl
  obtain ⟨f, run, fits⟩ := finish entry (agrees frame) next 0 (by rfl)
  exact ⟨f, .next prior run, fits⟩



private theorem tailWrite {s t : State} (h : Tail s t) (r : BitVec 5) (v : Addr)
    (clobber : r ∈ [1#5, 3#5, 4#5, 5#5]) : Tail s (write t (.gpr r) v) := by
  have not2 : (2#5 : BitVec 5) ≠ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at clobber
    rcases clobber with rfl | rfl | rfl | rfl <;> decide
  have not30 : (30#5 : BitVec 5) ≠ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at clobber
    rcases clobber with rfl | rfl | rfl | rfl <;> decide
  refine ⟨(preserved t r v 2 not2).trans h.output, (preserved t r v 30 not30).trans h.link,
    h.stack, h.running, h.trace, h.memory, h.environment, ?_⟩
  intro i keep
  have other : i ≠ r := fun hit => keep (by simp [hit, clobber])
  exact (preserved t r v i other).trans (h.regs i keep)

private theorem tailCmp {s t : State} (h : Tail s t) (a b : Addr) : Tail s (cmp t a b) :=
  ⟨h.output, h.link, h.stack, h.running, h.trace, h.memory, h.environment, h.regs⟩

private theorem tailPC {s t : State} (h : Tail s t) (pc : Addr) : Tail s (t.setPC pc) :=
  ⟨h.output, h.link, h.stack, h.running, h.trace, h.memory, h.environment, h.regs⟩

private theorem selfWrite (s : State) (r : BitVec 5) (v : Addr) (nz : r ≠ 31#5) :
    (write s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [write, State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read,
    RegFile.write, nz]
theorem executes (base : Addr) (s : State) (q : Lookup) (entry : Entry base s q) :
    ∃ f, Retires (program base) (callTrace base s q) s f ∧ Exit s f (BitVec.ofNat 64 q.result) := by
  let a0 := s
  have frame0 : Tail s a0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have reg0_0 : a0.readReg64 .x0 = s.readReg64 .x0 := rfl
  have reg0_1 : a0.readReg64 x1 = inputAddr s := rfl
  have pc0 : a0.pc = base + 0#64 := by simpa using entry.pc
  let a1 := write a0 x1 q.handle
  have frame1 : Tail s a1 := tailWrite frame0 1#5 (q.handle) (by decide)
  have reg1_0 : a1.readReg64 .x0 = _ := (preserved a0 1#5 (q.handle) 0#5 (by decide)).trans reg0_0
  have reg1_1 : a1.readReg64 x1 = _ := selfWrite a0 1#5 (q.handle) (by decide)
  have pc1 : a1.pc = base + 4#64 := by
    change a0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (b := q) (s := a0) (t := a1)
    (frame0.memory.symm ▸ entry.loaded) (frame0.running.trans entry.running) pc0
    (by change s.mem.canRead (inputAddr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.inputReadable)
    (by change (a0.pc, some (false, inputAddr s + 0#64, 8)) = _; rw [pc0]; change (base + 0#64, some (false, inputAddr s + 0#64, 8)) =
      (base + 0#64, some (false, inputAddr s, 8)); simp only [BitVec.add_zero]) (by change write a0 x1 (s.mem.read64 (inputAddr s + 0#64)) = _; rw [BitVec.add_zero, entry.handleWord])
  let a2 := write a1 x3 (BitVec.ofNat 64 q.key)
  have frame2 : Tail s a2 := tailWrite frame1 3#5 (BitVec.ofNat 64 q.key) (by decide)
  have reg2_0 : a2.readReg64 .x0 = _ := (preserved a1 3#5 (BitVec.ofNat 64 q.key) 0#5 (by decide)).trans reg1_0
  have reg2_1 : a2.readReg64 x1 = _ := (preserved a1 3#5 (BitVec.ofNat 64 q.key) 1#5 (by decide)).trans reg1_1
  have reg2_3 : a2.readReg64 x3 = _ := selfWrite a1 3#5 (BitVec.ofNat 64 q.key) (by decide)
  have pc2 : a2.pc = base + 8#64 := by
    change a1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have o1 := observeAt 1 (initial := s) (b := q) (s := a1) (t := a2)
    (frame1.memory.symm ▸ entry.loaded) (frame1.running.trans entry.running) pc1
    trivial
    (by change (a1.pc, none) = _; rw [pc1]; rfl) (by change write a1 x3 (lowWord (a1.readReg64 x1)) = _; rw [reg1_1, show lowWord q.handle = BitVec.ofNat 64 q.key from q.keyWord])
  clear_value a1
  let a3 := write a2 x4 (BitVec.ofNat 64 q.geometry.count)
  have frame3 : Tail s a3 := tailWrite frame2 4#5 (BitVec.ofNat 64 q.geometry.count) (by decide)
  have reg3_0 : a3.readReg64 .x0 = _ := (preserved a2 4#5 (BitVec.ofNat 64 q.geometry.count) 0#5 (by decide)).trans reg2_0
  have reg3_1 : a3.readReg64 x1 = _ := (preserved a2 4#5 (BitVec.ofNat 64 q.geometry.count) 1#5 (by decide)).trans reg2_1
  have reg3_3 : a3.readReg64 x3 = _ := (preserved a2 4#5 (BitVec.ofNat 64 q.geometry.count) 3#5 (by decide)).trans reg2_3
  have reg3_4 : a3.readReg64 x4 = _ := selfWrite a2 4#5 (BitVec.ofNat 64 q.geometry.count) (by decide)
  have pc3 : a3.pc = base + 12#64 := by
    change a2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have o2 := observeAt 2 (initial := s) (b := q) (s := a2) (t := a3)
    (frame2.memory.symm ▸ entry.loaded) (frame2.running.trans entry.running) pc2
    (by change a2.mem.canRead (a2.readReg64 .x0 + 1320#64) 8 = true; rw [frame2.memory, reg2_0]; exact entry.countReadable)
    (by change (a2.pc, some (false, a2.readReg64 .x0 + 1320#64, 8)) = _; rw [pc2, reg2_0]; rfl) (by change write a2 x4 (a2.mem.read64 (a2.readReg64 .x0 + 1320#64)) = _; rw [frame2.memory, reg2_0]; exact congrArg (write a2 x4) entry.countWord)
  clear_value a2
  let a4 := cmp a3 (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count)
  have frame4 : Tail s a4 := tailCmp frame3 (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count)
  have reg4_0 : a4.readReg64 .x0 = _ := reg3_0
  have reg4_1 : a4.readReg64 x1 = _ := reg3_1
  have reg4_3 : a4.readReg64 x3 = _ := reg3_3
  have reg4_4 : a4.readReg64 x4 = _ := reg3_4
  have flag4 : a4.pstate.c = (compareFlags (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count)).c := rfl
  have pc4 : a4.pc = base + 16#64 := by
    change a3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have o3 := observeAt 3 (initial := s) (b := q) (s := a3) (t := a4)
    (frame3.memory.symm ▸ entry.loaded) (frame3.running.trans entry.running) pc3
    trivial
    (by change (a3.pc, none) = _; rw [pc3]; rfl) (by change cmp a3 (a3.readReg64 x3) (a3.readReg64 x4) = _; rw [reg3_3, reg3_4])
  clear_value a3
  by_cases keyInside : q.key < q.geometry.count
  ·
    let a5 := a4.advancePC
    have frame5 : Tail s a5 := tailPC frame4 _
    have reg5_0 : a5.readReg64 .x0 = _ := reg4_0
    have reg5_1 : a5.readReg64 x1 = _ := reg4_1
    have reg5_3 : a5.readReg64 x3 = _ := reg4_3
    have reg5_4 : a5.readReg64 x4 = _ := reg4_4
    have pc5 : a5.pc = base + 20#64 := by
      change a4.pc + 4#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a5)
      (frame4.memory.symm ▸ entry.loaded) (frame4.running.trans entry.running) pc4
      trivial
      (by change (a4.pc, none) = _; rw [pc4]; rfl) (by change branch a4 a4.pstate.c 60 = _; rw [flag4, lower_branch q.keyBound keyInside]; rfl)
    clear_value a4
    let a6 := write a5 x5 (BitVec.ofNat 64 q.map)
    have frame6 : Tail s a6 := tailWrite frame5 5#5 (BitVec.ofNat 64 q.map) (by decide)
    have reg6_0 : a6.readReg64 .x0 = _ := (preserved a5 5#5 (BitVec.ofNat 64 q.map) 0#5 (by decide)).trans reg5_0
    have reg6_1 : a6.readReg64 x1 = _ := (preserved a5 5#5 (BitVec.ofNat 64 q.map) 1#5 (by decide)).trans reg5_1
    have reg6_3 : a6.readReg64 x3 = _ := (preserved a5 5#5 (BitVec.ofNat 64 q.map) 3#5 (by decide)).trans reg5_3
    have reg6_4 : a6.readReg64 x4 = _ := (preserved a5 5#5 (BitVec.ofNat 64 q.map) 4#5 (by decide)).trans reg5_4
    have reg6_5 : a6.readReg64 x5 = _ := selfWrite a5 5#5 (BitVec.ofNat 64 q.map) (by decide)
    have pc6 : a6.pc = base + 24#64 := by
      change a5.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (b := q) (s := a5) (t := a6)
      (frame5.memory.symm ▸ entry.loaded) (frame5.running.trans entry.running) pc5
      (by change a5.mem.canRead (a5.readReg64 .x0 + 1488#64) 8 = true; rw [frame5.memory, reg5_0]; exact entry.mapReadable)
      (by change (a5.pc, some (false, a5.readReg64 .x0 + 1488#64, 8)) = _; rw [pc5, reg5_0]; rfl) (by change write a5 x5 (a5.mem.read64 (a5.readReg64 .x0 + 1488#64)) = _; rw [frame5.memory, reg5_0]; exact congrArg (write a5 x5) entry.mapWord)
    clear_value a5
    let a7 := write a6 x5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map)
    have frame7 : Tail s a7 := tailWrite frame6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) (by decide)
    have reg7_0 : a7.readReg64 .x0 = _ := (preserved a6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) 0#5 (by decide)).trans reg6_0
    have reg7_1 : a7.readReg64 x1 = _ := (preserved a6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) 1#5 (by decide)).trans reg6_1
    have reg7_3 : a7.readReg64 x3 = _ := (preserved a6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) 3#5 (by decide)).trans reg6_3
    have reg7_4 : a7.readReg64 x4 = _ := (preserved a6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) 4#5 (by decide)).trans reg6_4
    have reg7_5 : a7.readReg64 x5 = _ := selfWrite a6 5#5 (s.readReg64 .x0 + BitVec.ofNat 64 q.map) (by decide)
    have pc7 : a7.pc = base + 28#64 := by
      change a6.pc + 4#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have o6 := observeAt 6 (initial := s) (b := q) (s := a6) (t := a7)
      (frame6.memory.symm ▸ entry.loaded) (frame6.running.trans entry.running) pc6
      trivial
      (by change (a6.pc, none) = _; rw [pc6]; rfl) (by change write a6 x5 (a6.readReg64 .x0 + a6.readReg64 x5) = _; rw [reg6_0, reg6_5])
    clear_value a6
    let a8 := write a7 x3 (q.index.setWidth 64)
    have frame8 : Tail s a8 := tailWrite frame7 3#5 (q.index.setWidth 64) (by decide)
    have reg8_0 : a8.readReg64 .x0 = _ := (preserved a7 3#5 (q.index.setWidth 64) 0#5 (by decide)).trans reg7_0
    have reg8_1 : a8.readReg64 x1 = _ := (preserved a7 3#5 (q.index.setWidth 64) 1#5 (by decide)).trans reg7_1
    have reg8_4 : a8.readReg64 x4 = _ := (preserved a7 3#5 (q.index.setWidth 64) 4#5 (by decide)).trans reg7_4
    have reg8_5 : a8.readReg64 x5 = _ := (preserved a7 3#5 (q.index.setWidth 64) 5#5 (by decide)).trans reg7_5
    have reg8_3 : a8.readReg64 x3 = _ := selfWrite a7 3#5 (q.index.setWidth 64) (by decide)
    have pc8 : a8.pc = base + 32#64 := by
      change a7.pc + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a8)
      (frame7.memory.symm ▸ entry.loaded) (frame7.running.trans entry.running) pc7
      (by change a7.mem.canRead (a7.readReg64 x5 + (a7.readReg64 x3 <<< (2 : Nat))) 4  = true; rw [frame7.memory, reg7_5, reg7_3, q.mapAddress]; exact entry.indexReadable keyInside)
      (by change (a7.pc, some (false, a7.readReg64 x5 + (a7.readReg64 x3 <<< (2 : Nat)), 4)) = _; rw [pc7]; rw [reg7_5, reg7_3, q.mapAddress]; rfl) (by change write a7 x3 ((a7.mem.read32 (a7.readReg64 x5 + (a7.readReg64 x3 <<< (2 : Nat)))).setWidth 64) = _; rw [frame7.memory, reg7_5, reg7_3, q.mapAddress]; change write a7 x3 ((s.mem.read32 (stateAddr s q.mapWord)).setWidth 64) = _; rw [entry.indexWord keyInside])
    clear_value a7
    let a9 := cmp a8 (q.index.setWidth 64) (BitVec.ofNat 64 q.geometry.count)
    have frame9 : Tail s a9 := tailCmp frame8 (q.index.setWidth 64) (BitVec.ofNat 64 q.geometry.count)
    have reg9_0 : a9.readReg64 .x0 = _ := reg8_0
    have reg9_1 : a9.readReg64 x1 = _ := reg8_1
    have reg9_3 : a9.readReg64 x3 = _ := reg8_3
    have reg9_4 : a9.readReg64 x4 = _ := reg8_4
    have reg9_5 : a9.readReg64 x5 = _ := reg8_5
    have flag9 : a9.pstate.c = (compareFlags (q.index.setWidth 64) (BitVec.ofNat 64 q.geometry.count)).c := rfl
    have pc9 : a9.pc = base + 36#64 := by
      change a8.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have o8 := observeAt 8 (initial := s) (b := q) (s := a8) (t := a9)
      (frame8.memory.symm ▸ entry.loaded) (frame8.running.trans entry.running) pc8
      trivial
      (by change (a8.pc, none) = _; rw [pc8]; rfl) (by change cmp a8 (a8.readReg64 x3) (a8.readReg64 x4) = _; rw [reg8_3, reg8_4])
    clear_value a8
    by_cases indexInside : q.index.toNat < q.geometry.count
    ·
      let a10 := a9.advancePC
      have frame10 : Tail s a10 := tailPC frame9 _
      have reg10_0 : a10.readReg64 .x0 = _ := reg9_0
      have reg10_1 : a10.readReg64 x1 = _ := reg9_1
      have reg10_3 : a10.readReg64 x3 = _ := reg9_3
      have reg10_4 : a10.readReg64 x4 = _ := reg9_4
      have reg10_5 : a10.readReg64 x5 = _ := reg9_5
      have pc10 : a10.pc = base + 40#64 := by
        change a9.pc + 4#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a10)
        (frame9.memory.symm ▸ entry.loaded) (frame9.running.trans entry.running) pc9
        trivial
        (by change (a9.pc, none) = _; rw [pc9]; rfl) (by change branch a9 a9.pstate.c 40 = _; rw [flag9, lower_branch q.indexBound indexInside]; rfl)
      clear_value a9
      let a11 := write a10 x4 (BitVec.ofNat 64 q.geometry.start)
      have frame11 : Tail s a11 := tailWrite frame10 4#5 (BitVec.ofNat 64 q.geometry.start) (by decide)
      have reg11_0 : a11.readReg64 .x0 = _ := (preserved a10 4#5 (BitVec.ofNat 64 q.geometry.start) 0#5 (by decide)).trans reg10_0
      have reg11_1 : a11.readReg64 x1 = _ := (preserved a10 4#5 (BitVec.ofNat 64 q.geometry.start) 1#5 (by decide)).trans reg10_1
      have reg11_3 : a11.readReg64 x3 = _ := (preserved a10 4#5 (BitVec.ofNat 64 q.geometry.start) 3#5 (by decide)).trans reg10_3
      have reg11_5 : a11.readReg64 x5 = _ := (preserved a10 4#5 (BitVec.ofNat 64 q.geometry.start) 5#5 (by decide)).trans reg10_5
      have reg11_4 : a11.readReg64 x4 = _ := selfWrite a10 4#5 (BitVec.ofNat 64 q.geometry.start) (by decide)
      have pc11 : a11.pc = base + 44#64 := by
        change a10.pc + 4#64 = _
        rw [pc10, BitVec.add_assoc]
        rfl
      have o10 := observeAt 10 (initial := s) (b := q) (s := a10) (t := a11)
        (frame10.memory.symm ▸ entry.loaded) (frame10.running.trans entry.running) pc10
        (by change a10.mem.canRead (a10.readReg64 .x0 + 1312#64) 8 = true; rw [frame10.memory, reg10_0]; exact entry.startReadable)
        (by change (a10.pc, some (false, a10.readReg64 .x0 + 1312#64, 8)) = _; rw [pc10, reg10_0]; rfl) (by change write a10 x4 (a10.mem.read64 (a10.readReg64 .x0 + 1312#64)) = _; rw [frame10.memory, reg10_0]; exact congrArg (write a10 x4) entry.startWord)
      clear_value a10
      let a12 := write a11 x5 368
      have frame12 : Tail s a12 := tailWrite frame11 5#5 (368) (by decide)
      have reg12_0 : a12.readReg64 .x0 = _ := (preserved a11 5#5 (368) 0#5 (by decide)).trans reg11_0
      have reg12_1 : a12.readReg64 x1 = _ := (preserved a11 5#5 (368) 1#5 (by decide)).trans reg11_1
      have reg12_3 : a12.readReg64 x3 = _ := (preserved a11 5#5 (368) 3#5 (by decide)).trans reg11_3
      have reg12_4 : a12.readReg64 x4 = _ := (preserved a11 5#5 (368) 4#5 (by decide)).trans reg11_4
      have reg12_5 : a12.readReg64 x5 = _ := selfWrite a11 5#5 (368) (by decide)
      have pc12 : a12.pc = base + 48#64 := by
        change a11.pc + 4#64 = _
        rw [pc11, BitVec.add_assoc]
        rfl
      have o11 := observeAt 11 (initial := s) (b := q) (s := a11) (t := a12)
        (frame11.memory.symm ▸ entry.loaded) (frame11.running.trans entry.running) pc11
        trivial
        (by change (a11.pc, none) = _; rw [pc11]; rfl) (by rfl)
      clear_value a11
      let a13 := write a12 x3 (BitVec.ofNat 64 q.slot)
      have frame13 : Tail s a13 := tailWrite frame12 3#5 (BitVec.ofNat 64 q.slot) (by decide)
      have reg13_0 : a13.readReg64 .x0 = _ := (preserved a12 3#5 (BitVec.ofNat 64 q.slot) 0#5 (by decide)).trans reg12_0
      have reg13_1 : a13.readReg64 x1 = _ := (preserved a12 3#5 (BitVec.ofNat 64 q.slot) 1#5 (by decide)).trans reg12_1
      have reg13_4 : a13.readReg64 x4 = _ := (preserved a12 3#5 (BitVec.ofNat 64 q.slot) 4#5 (by decide)).trans reg12_4
      have reg13_5 : a13.readReg64 x5 = _ := (preserved a12 3#5 (BitVec.ofNat 64 q.slot) 5#5 (by decide)).trans reg12_5
      have reg13_3 : a13.readReg64 x3 = _ := selfWrite a12 3#5 (BitVec.ofNat 64 q.slot) (by decide)
      have pc13 : a13.pc = base + 52#64 := by
        change a12.pc + 4#64 = _
        rw [pc12, BitVec.add_assoc]
        rfl
      have o12 := observeAt 12 (initial := s) (b := q) (s := a12) (t := a13)
        (frame12.memory.symm ▸ entry.loaded) (frame12.running.trans entry.running) pc12
        trivial
        (by change (a12.pc, none) = _; rw [pc12]; rfl) (by change write a12 x3 (a12.readReg64 x3 * a12.readReg64 x5 + a12.readReg64 x4) = _; rw [reg12_3, reg12_5, reg12_4]; exact congrArg (write a12 x3) q.slotWord)
      clear_value a12
      let a14 := write a13 x4 (stateAddr s q.slot)
      have frame14 : Tail s a14 := tailWrite frame13 4#5 (stateAddr s q.slot) (by decide)
      have reg14_0 : a14.readReg64 .x0 = _ := (preserved a13 4#5 (stateAddr s q.slot) 0#5 (by decide)).trans reg13_0
      have reg14_1 : a14.readReg64 x1 = _ := (preserved a13 4#5 (stateAddr s q.slot) 1#5 (by decide)).trans reg13_1
      have reg14_3 : a14.readReg64 x3 = _ := (preserved a13 4#5 (stateAddr s q.slot) 3#5 (by decide)).trans reg13_3
      have reg14_5 : a14.readReg64 x5 = _ := (preserved a13 4#5 (stateAddr s q.slot) 5#5 (by decide)).trans reg13_5
      have reg14_4 : a14.readReg64 x4 = _ := selfWrite a13 4#5 (stateAddr s q.slot) (by decide)
      have pc14 : a14.pc = base + 56#64 := by
        change a13.pc + 4#64 = _
        rw [pc13, BitVec.add_assoc]
        rfl
      have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a14)
        (frame13.memory.symm ▸ entry.loaded) (frame13.running.trans entry.running) pc13
        trivial
        (by change (a13.pc, none) = _; rw [pc13]; rfl) (by change write a13 x4 (a13.readReg64 .x0 + a13.readReg64 x3) = _; rw [reg13_0, reg13_3]; rfl)
      clear_value a13
      let a15 := write a14 x5 (q.live.setWidth 64)
      have frame15 : Tail s a15 := tailWrite frame14 5#5 (q.live.setWidth 64) (by decide)
      have reg15_0 : a15.readReg64 .x0 = _ := (preserved a14 5#5 (q.live.setWidth 64) 0#5 (by decide)).trans reg14_0
      have reg15_1 : a15.readReg64 x1 = _ := (preserved a14 5#5 (q.live.setWidth 64) 1#5 (by decide)).trans reg14_1
      have reg15_3 : a15.readReg64 x3 = _ := (preserved a14 5#5 (q.live.setWidth 64) 3#5 (by decide)).trans reg14_3
      have reg15_4 : a15.readReg64 x4 = _ := (preserved a14 5#5 (q.live.setWidth 64) 4#5 (by decide)).trans reg14_4
      have reg15_5 : a15.readReg64 x5 = _ := selfWrite a14 5#5 (q.live.setWidth 64) (by decide)
      have pc15 : a15.pc = base + 60#64 := by
        change a14.pc + 4#64 = _
        rw [pc14, BitVec.add_assoc]
        rfl
      have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a15)
        (frame14.memory.symm ▸ entry.loaded) (frame14.running.trans entry.running) pc14
        (by change a14.mem.canRead (a14.readReg64 x4 + 4#64) 4 = true; rw [frame14.memory, reg14_4, (show stateAddr s q.slot + 4#64 = stateAddr s (q.slot + liveField) from field_address s q.slot liveField)]; exact entry.liveReadable indexInside)
        (by change (a14.pc, some (false, a14.readReg64 x4 + 4#64, 4)) = _; rw [pc14]; rw [reg14_4, (show stateAddr s q.slot + 4#64 = stateAddr s (q.slot + liveField) from field_address s q.slot liveField)]; rfl) (by change write a14 x5 ((a14.mem.read32 (a14.readReg64 x4 + 4#64)).setWidth 64) = _; rw [frame14.memory, reg14_4, (show stateAddr s q.slot + 4#64 = stateAddr s (q.slot + liveField) from field_address s q.slot liveField), entry.liveWord indexInside])
      clear_value a14
      by_cases live : q.live = (0 : BitVec 32)
      ·
        let endpoint := a15.setPC (a15.pc + 16#64)
        have target : endpoint.pc = base + 76#64 := by
          change a15.pc + 16#64 = _
          rw [pc15, BitVec.add_assoc]
          rfl
        have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := endpoint)
          (frame15.memory.symm ▸ entry.loaded) (frame15.running.trans entry.running) pc15
          trivial
          (by change (a15.pc, none) = _; rw [pc15]; rfl) (by change branch a15 (lowWord (a15.readReg64 x5) == 0#64) 16 = _; rw [reg15_5, regWord, zeroWord, live]; rfl)
        have frame : Tail s endpoint := tailPC frame15 _
        obtain ⟨f, tail, exit⟩ := miss entry frame target
        refine ⟨f, ?_, ?_⟩
        · have trace := Retires.next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (tail))))))))))))))))
          simp only [callTrace, path, keyInside, indexInside, live, not_false_eq_true, not_true_eq_false, if_true, if_false]; exact trace
        · simpa [Lookup.result, keyInside, indexInside, live] using exit
      ·
        let a16 := a15.advancePC
        have frame16 : Tail s a16 := tailPC frame15 _
        have reg16_0 : a16.readReg64 .x0 = _ := reg15_0
        have reg16_1 : a16.readReg64 x1 = _ := reg15_1
        have reg16_3 : a16.readReg64 x3 = _ := reg15_3
        have reg16_4 : a16.readReg64 x4 = _ := reg15_4
        have reg16_5 : a16.readReg64 x5 = _ := reg15_5
        have pc16 : a16.pc = base + 64#64 := by
          change a15.pc + 4#64 = _
          rw [pc15, BitVec.add_assoc]
          rfl
        have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a16)
          (frame15.memory.symm ▸ entry.loaded) (frame15.running.trans entry.running) pc15
          trivial
          (by change (a15.pc, none) = _; rw [pc15]; rfl) (by change branch a15 (lowWord (a15.readReg64 x5) == 0#64) 16 = _; rw [reg15_5, regWord, zeroWord, show (q.live == 0#32) = false from beq_eq_false_iff_ne.mpr live]; rfl)
        clear_value a15
        let a17 := write a16 x5 q.id
        have frame17 : Tail s a17 := tailWrite frame16 5#5 (q.id) (by decide)
        have reg17_0 : a17.readReg64 .x0 = _ := (preserved a16 5#5 (q.id) 0#5 (by decide)).trans reg16_0
        have reg17_1 : a17.readReg64 x1 = _ := (preserved a16 5#5 (q.id) 1#5 (by decide)).trans reg16_1
        have reg17_3 : a17.readReg64 x3 = _ := (preserved a16 5#5 (q.id) 3#5 (by decide)).trans reg16_3
        have reg17_4 : a17.readReg64 x4 = _ := (preserved a16 5#5 (q.id) 4#5 (by decide)).trans reg16_4
        have reg17_5 : a17.readReg64 x5 = _ := selfWrite a16 5#5 (q.id) (by decide)
        have pc17 : a17.pc = base + 68#64 := by
          change a16.pc + 4#64 = _
          rw [pc16, BitVec.add_assoc]
          rfl
        have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
          (frame16.memory.symm ▸ entry.loaded) (frame16.running.trans entry.running) pc16
          (by change a16.mem.canRead (a16.readReg64 x4 + 16#64) 8 = true; rw [frame16.memory, reg16_4, (show stateAddr s q.slot + 16#64 = stateAddr s (q.slot + idField) from field_address s q.slot idField)]; exact entry.idReadable indexInside live)
          (by change (a16.pc, some (false, a16.readReg64 x4 + 16#64, 8)) = _; rw [pc16]; rw [reg16_4, (show stateAddr s q.slot + 16#64 = stateAddr s (q.slot + idField) from field_address s q.slot idField)]; rfl) (by change write a16 x5 (a16.mem.read64 (a16.readReg64 x4 + 16#64)) = _; rw [frame16.memory, reg16_4, (show stateAddr s q.slot + 16#64 = stateAddr s (q.slot + idField) from field_address s q.slot idField), entry.idWord indexInside live])
        clear_value a16
        let a18 := cmp a17 q.id q.handle
        have frame18 : Tail s a18 := tailCmp frame17 q.id q.handle
        have reg18_0 : a18.readReg64 .x0 = _ := reg17_0
        have reg18_1 : a18.readReg64 x1 = _ := reg17_1
        have reg18_3 : a18.readReg64 x3 = _ := reg17_3
        have reg18_4 : a18.readReg64 x4 = _ := reg17_4
        have reg18_5 : a18.readReg64 x5 = _ := reg17_5
        have flag18 : a18.pstate.z = (compareFlags q.id q.handle).z := rfl
        have pc18 : a18.pc = base + 72#64 := by
          change a17.pc + 4#64 = _
          rw [pc17, BitVec.add_assoc]
          rfl
        have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
          (frame17.memory.symm ▸ entry.loaded) (frame17.running.trans entry.running) pc17
          trivial
          (by change (a17.pc, none) = _; rw [pc17]; rfl) (by change cmp a17 (a17.readReg64 x5) (a17.readReg64 x1) = _; rw [reg17_5, reg17_1])
        clear_value a17
        by_cases same : q.id = q.handle
        ·
          let endpoint := a18.setPC (a18.pc + 8#64)
          have target : endpoint.pc = base + 80#64 := by
            change a18.pc + 8#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := endpoint)
            (frame18.memory.symm ▸ entry.loaded) (frame18.running.trans entry.running) pc18
            trivial
            (by change (a18.pc, none) = _; rw [pc18]; rfl) (by change branch a18 a18.pstate.z 8 = _; rw [flag18, Libp2p.ShellSize.ARM64.compare_zero, same, BEq.rfl]; rfl)
          have frame : Tail s endpoint := tailPC frame18 _
          obtain ⟨f, tail, exit⟩ := finish entry frame target (BitVec.ofNat 64 q.slot) reg18_3
          refine ⟨f, ?_, ?_⟩
          · have trace := Retires.next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (tail)))))))))))))))))))
            rw [callTrace, path, if_pos keyInside, if_pos indexInside, if_pos live, if_pos same]; exact trace
          · rw [Lookup.result, if_pos keyInside, if_pos indexInside, if_pos live, if_pos same]; exact exit
        ·
          let endpoint := a18.advancePC
          have target : endpoint.pc = base + 76#64 := by
            change a18.pc + 4#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := endpoint)
            (frame18.memory.symm ▸ entry.loaded) (frame18.running.trans entry.running) pc18
            trivial
            (by change (a18.pc, none) = _; rw [pc18]; rfl) (by change branch a18 a18.pstate.z 8 = _; rw [flag18, Libp2p.ShellSize.ARM64.compare_zero, show (q.id == q.handle) = false from beq_eq_false_iff_ne.mpr same]; rfl)
          have frame : Tail s endpoint := tailPC frame18 _
          obtain ⟨f, tail, exit⟩ := miss entry frame target
          refine ⟨f, ?_, ?_⟩
          · have trace := Retires.next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (tail)))))))))))))))))))
            rw [callTrace, path, if_pos keyInside, if_pos indexInside, if_pos live, if_neg same]; exact trace
          · rw [Lookup.result, if_pos keyInside, if_pos indexInside, if_pos live, if_neg same]; exact exit
    ·
      let endpoint := a9.setPC (a9.pc + 40#64)
      have target : endpoint.pc = base + 76#64 := by
        change a9.pc + 40#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := endpoint)
        (frame9.memory.symm ▸ entry.loaded) (frame9.running.trans entry.running) pc9
        trivial
        (by change (a9.pc, none) = _; rw [pc9]; rfl) (by change branch a9 a9.pstate.c 40 = _; rw [flag9, upper_branch q.indexBound indexInside]; rfl)
      have frame : Tail s endpoint := tailPC frame9 _
      obtain ⟨f, tail, exit⟩ := miss entry frame target
      refine ⟨f, ?_, ?_⟩
      · have trace := Retires.next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (tail))))))))))
        simp only [callTrace, path, keyInside, indexInside, not_false_eq_true, not_true_eq_false, if_true, if_false]; exact trace
      · simpa [Lookup.result, keyInside, indexInside] using exit
  ·
    let endpoint := a4.setPC (a4.pc + 60#64)
    have target : endpoint.pc = base + 76#64 := by
      change a4.pc + 60#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := endpoint)
      (frame4.memory.symm ▸ entry.loaded) (frame4.running.trans entry.running) pc4
      trivial
      (by change (a4.pc, none) = _; rw [pc4]; rfl) (by change branch a4 a4.pstate.c 60 = _; rw [flag4, upper_branch q.keyBound keyInside]; rfl)
    have frame : Tail s endpoint := tailPC frame4 _
    obtain ⟨f, tail, exit⟩ := miss entry frame target
    refine ⟨f, ?_, ?_⟩
    · have trace := Retires.next o0 (.next o1 (.next o2 (.next o3 (.next o4 (tail)))))
      simp only [callTrace, path, keyInside, not_false_eq_true, not_true_eq_false, if_true, if_false]; exact trace
    · simpa [Lookup.result, keyInside] using exit

end Libp2p.QStreamOf.ARM64
