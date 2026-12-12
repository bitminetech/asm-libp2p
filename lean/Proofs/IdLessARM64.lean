import Proofs.IdLessARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.IdLess.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

abbrev pcAt (base : Addr) (n : Nat) : Addr := atByte base (4 * n)

theorem observeAt {base : Addr} {initial s t : State} (site : Fin 21) (index : Nat)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = pcAt base site.val)
    (grant : accessGranted s instructions[site.val])
    (observed : observe s instructions[site.val] = eventAt base initial (site.val, index))
    (transition : effect site s = t) :
    ObservedStep (program base) s t (eventAt base initial (site.val, index)) := by
  rw [← transition, ← instruction_effect base site s grant, ← observed]
  apply ObservedStep.exec _ running _ (List.getElem_mem _) grant
  rw [pc]
  exact fetch_instruction loaded site

theorem Retires.trans {p : Program} {xs ys : List Access} {s t u : State}
    (a : Retires p xs s t) (b : Retires p ys t u) :
    Retires p (xs ++ ys) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

theorem branchCompare (a b : Addr) :
    (!(compareFlags a b).c) = decide (a.toNat < b.toNat) := by
  rw [compare_carry]
  by_cases lt : a.toNat < b.toNat
  · simp [lt, Nat.not_le.mpr lt]
  · simp [lt, Nat.le_of_not_gt lt]

theorem byteCompare (a b : BitVec 8) :
    (!(cmp32 (a.setWidth 64) (b.setWidth 64)).c) = decide (a.toNat < b.toNat) ∧
      ((cmp32 (a.setWidth 64) (b.setWidth 64)).c &&
        !(cmp32 (a.setWidth 64) (b.setWidth 64)).z) = decide (b.toNat < a.toNat) := by
  simp only [cmp32, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  let a32 := a.setWidth 32
  let b32 := b.setWidth 32
  let sum := 1#33 + ((~~~b32).setWidth 33 + a32.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    have ha := a.isLt
    have hb := b.isLt
    simp only [sum, a32, b32, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  have carry : (AddWithCarry32 a32 (~~~b32) true).2.c = decide (b.toNat ≤ a.toNat) := by
    change sum.msb = _
    rw [BitVec.msb_eq_decide, sumNat]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have zero : (AddWithCarry32 a32 (~~~b32) true).2.z = decide (a.toNat = b.toNat) := by
    change ((sum.setWidth 32) == 0#32) = _
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, sumNat]
    change (2^32 - b.toNat + a.toNat) % (2^32) = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  change (!(AddWithCarry32 a32 (~~~b32) true).2.c) = _ ∧ _ = _
  rw [carry, zero]
  rcases Nat.lt_trichotomy a.toNat b.toNat with lt | eq | gt
  · simp [lt, Nat.not_le.mpr lt, Nat.ne_of_lt lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · simp [eq]
  · simp [gt, Nat.le_of_lt gt, Nat.ne_of_gt gt, Nat.not_lt_of_ge (Nat.le_of_lt gt)]

structure Preserved (initial s : State) : Prop where
  lr : s.readReg64 .lr = initial.readReg64 .lr
  sp : s.sp = initial.sp
  ambient : ambient s = ambient initial
  gpr : ∀ reg : BitVec 5, reg ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5] →
    s.readReg64 (.gpr reg) = initial.readReg64 (.gpr reg)

theorem Preserved.refl (s : State) : Preserved s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Preserved.trans {s t u : State} (a : Preserved s t) (b : Preserved t u) :
    Preserved s u := ⟨b.lr.trans a.lr, b.sp.trans a.sp, b.ambient.trans a.ambient,
      fun r h => (b.gpr r h).trans (a.gpr r h)⟩

structure LoopInv (base : Addr) (initial : State) (input : Input) (i : Nat)
    (left right : List UInt8) (s : State) : Prop where
  pc : s.pc = pcAt base 5
  mem : s.mem = initial.mem
  running : s.status = .Running
  kept : Preserved initial s
  leftDrop : input.left.drop i = left
  rightDrop : input.right.drop i = right
  leftIndex : i ≤ input.left.length
  rightIndex : i ≤ input.right.length
  result : less input.left input.right = less left right
  leftCursor : s.readReg64 .x0 = atByte (initial.readReg64 .x0) i
  rightCursor : s.readReg64 x2 = atByte (initial.readReg64 x2) i
  leftLength : s.readReg64 x1 = BitVec.ofNat 64 input.left.length
  rightLength : s.readReg64 x3 = BitVec.ofNat 64 input.right.length
  remaining : s.readReg64 x4 = BitVec.ofNat 64 (min left.length right.length)
  output : s.readReg64 x7 = initial.readReg64 x4

private theorem wordNat {n : Nat} (h : n ≤ capacity) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold capacity at h
  omega

private theorem nextPC {base cursor : Addr} (n : Nat)
    (pc : cursor = pcAt base n) : cursor + 4#64 = pcAt base (n + 1) := by
  rw [pc]
  simp [atByte, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem init (base : Addr) (s : State) (input : Input) (e : Entry base s input) :
    ∃ next, Retires (program base) (([0, 1, 2, 3, 4].map (·, 0)).map (eventAt base s)) s next ∧
      LoopInv base s input 0 input.left input.right next := by
  let l := BitVec.ofNat 64 input.left.length
  let r := BitVec.ofNat 64 input.right.length
  let a := write s x1 l
  let b := write a x3 r
  let c := write b x7 (s.readReg64 x4)
  let d := (c.setPState (compareFlags l r)).advancePC
  let next := write d x4 (BitVec.ofNat 64 (min input.left.length input.right.length))
  have pc0 : s.pc = pcAt base 0 := by simpa [atByte] using e.pc
  have pc1 : a.pc = pcAt base 1 := nextPC 0 pc0
  have pc2 : b.pc = pcAt base 2 := nextPC 1 pc1
  have pc3 : c.pc = pcAt base 3 := nextPC 2 pc2
  have pc4 : d.pc = pcAt base 4 := nextPC 3 pc3
  have pc5 : next.pc = pcAt base 5 := nextPC 4 pc4
  have carry : (!(compareFlags l r).c) = decide (input.left.length < input.right.length) := by
    rw [branchCompare, wordNat input.leftFits, wordNat input.rightFits]
  have step0 : effect 0 s = a := by
    change write s x1 (s.mem.read64 (s.readReg64 x1 + 0#64)) = a
    rw [BitVec.add_zero, e.leftLength]
  have step1 : effect 1 a = b := by
    change write a x3 (s.mem.read64 (s.readReg64 x3 + 0#64)) = b
    rw [BitVec.add_zero, e.rightLength]
  have step4 : effect 4 d = next := by
    change write d x4 (if !(compareFlags l r).c then l else r) = next
    rw [carry]
    dsimp [next, l, r]
    by_cases h : input.left.length < input.right.length
    · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]
  have o0 := observeAt 0 0 (initial := s) e.loaded e.running pc0
    (by change s.mem.canRead (s.readReg64 x1 + 0#64) 8 = true; simpa using e.leftLengthReadable)
    (by change (s.pc, some (false, s.readReg64 x1 + 0#64, 8)) = _;
        rw [pc0, BitVec.add_zero]; rfl) step0
  have o1 := observeAt 1 0 (initial := s) (s := a) e.loaded e.running pc1
    (by change s.mem.canRead (s.readReg64 x3 + 0#64) 8 = true; simpa using e.rightLengthReadable)
    (by change (a.pc, some (false, s.readReg64 x3 + 0#64, 8)) = _;
        rw [pc1, BitVec.add_zero]; rfl) step1
  have o2 := observeAt 2 0 (initial := s) (s := b) e.loaded e.running pc2 trivial
    (by change (b.pc, none) = _; rw [pc2]; rfl) (show effect 2 b = c from rfl)
  have o3 := observeAt 3 0 (initial := s) (s := c) e.loaded e.running pc3 trivial
    (by change (c.pc, none) = _; rw [pc3]; rfl) (show effect 3 c = d from rfl)
  have o4 := observeAt 4 0 (initial := s) (s := d) e.loaded e.running pc4 trivial
    (by change (d.pc, none) = _; rw [pc4]; rfl) step4
  refine ⟨next, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.done next))))), ?_⟩
  refine ⟨pc5, rfl, e.running, ?_, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro i preserve
    have h1 : i ≠ 1#5 := fun h => preserve (by simp [h])
    have h3 : i ≠ 3#5 := fun h => preserve (by simp [h])
    have h4 : i ≠ 4#5 := fun h => preserve (by simp [h])
    have h7 : i ≠ 7#5 := fun h => preserve (by simp [h])
    simp [next, d, c, b, a, write, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h1, h3, h4, h7, Ne.symm h1, Ne.symm h3, Ne.symm h4, Ne.symm h7]
  · change s.readReg64 .x0 = atByte (s.readReg64 .x0) 0
    simp [atByte]
  · change s.readReg64 x2 = atByte (s.readReg64 x2) 0
    simp [atByte]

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


private theorem outputImage {base : Addr} {s : State} {input : Input}
    (entry : Entry base s input) : HasImage base (referenceMemory s input) := by
  apply image_transport entry.loaded
  intro j
  apply write64_outside
  intro i eq
  exact entry.codeSeparate _ ⟨i, eq⟩ ⟨j, rfl⟩

structure Finished (initial final : State) (input : Input) : Prop where
  mem : final.mem = referenceMemory initial input
  returned : final.pc = initial.readReg64 .lr
  status : final.readReg64 .x0 = 0
  kept : Preserved initial final

private theorem finishCommon (base : Addr) (initial s : State) (input : Input)
    (entry : Entry base initial input) (index : Nat)
    (pc : s.pc = pcAt base 18) (ready : s.mem = initial.mem)
    (kept : Preserved initial s) (output : s.readReg64 x7 = initial.readReg64 x4)
    (answer : s.readReg64 x5 = BitVec.ofNat 64 input.result) (running : s.status = .Running) :
    ∃ final, Retires (program base) (([18, 19, 20].map (·, index)).map (eventAt base initial)) s final ∧
      Finished initial final input := by
  let a := (s.setMem (referenceMemory initial input)).advancePC
  let b := write a .x0 0
  let final := b.setPC (initial.readReg64 .lr)
  have pc19 : a.pc = pcAt base 19 := nextPC 18 pc
  have pc20 : b.pc = pcAt base 20 := nextPC 19 pc19
  have loaded : HasImage base s.mem := ready.symm ▸ entry.loaded
  have stored : effect 18 s = a := by
    change (s.setMem (s.mem.write64 (s.readReg64 x7) (s.readReg64 x5))).advancePC = a
    rw [ready, output, answer]
    rfl
  have o18 := observeAt 18 index (initial := initial) (s := s) loaded running pc
    (by change s.mem.canWrite (s.readReg64 x7 + 0#64) 8 = true;
        rw [ready, output, BitVec.add_zero]; exact entry.writable)
    (by change (s.pc, some (true, s.readReg64 x7 + 0#64, 8)) = _;
        rw [pc, output, BitVec.add_zero]; rfl) stored
  have o19 := observeAt 19 index (initial := initial) (s := a) (outputImage entry) running pc19 trivial
    (by change (a.pc, none) = _; rw [pc19]; rfl) (show effect 19 a = b from rfl)
  have o20 := observeAt 20 index (initial := initial) (s := b) (outputImage entry) running pc20 trivial
    (by change (b.pc, none) = _; rw [pc20]; rfl)
    (by change b.setPC (s.readReg64 .lr) = final; rw [kept.lr])
  refine ⟨final, .next o18 (.next o19 (.next o20 (.done final))), rfl, rfl, rfl, ?_⟩
  apply kept.trans
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro reg preserve
  have h : reg ≠ 0#5 := fun eq => preserve (by simp [eq])
  simp [final, b, a, write, State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, h, Ne.symm h]

private theorem finish (base : Addr) (initial s : State) (input : Input)
    (entry : Entry base initial input) (index : Nat) (isLess : Bool)
    (pc : s.pc = pcAt base (if isLess then 17 else 15))
    (ready : s.mem = initial.mem) (kept : Preserved initial s)
    (output : s.readReg64 x7 = initial.readReg64 x4)
    (answer : less input.left input.right = isLess) (running : s.status = .Running) :
    ∃ final, Retires (program base) ((finishSites isLess |>.map (·, index)).map (eventAt base initial)) s final ∧
      Finished initial final input := by
  have loaded : HasImage base s.mem := ready.symm ▸ entry.loaded
  cases isLess with
  | false =>
    let a := write s x5 0
    let b := a.setPC (pcAt base 18)
    have pc15 : s.pc = pcAt base 15 := pc
    have pc16 : a.pc = pcAt base 16 := nextPC 15 pc15
    have o15 := observeAt 15 index (initial := initial) (s := s) loaded running pc15 trivial
      (by change (s.pc, none) = _; rw [pc15]; rfl) (show effect 15 s = a from rfl)
    have o16 := observeAt 16 index (initial := initial) (s := a) loaded running pc16 trivial
      (by change (a.pc, none) = _; rw [pc16]; rfl)
      (by change a.setPC (a.pc + 8#64) = b; rw [pc16]; simp [b, atByte, BitVec.add_assoc])
    have kept' : Preserved initial b := by
      apply kept.trans
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro r h
      have neq : r ≠ 5#5 := fun eq => h (by simp [eq])
      simp [b, a, write, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, neq, Ne.symm neq]
    have result : b.readReg64 x5 = BitVec.ofNat 64 input.result := by
      change 0#64 = _
      simp [Input.result, answer]
    obtain ⟨final, run, complete⟩ := finishCommon base initial b input entry index rfl ready kept' output result running
    exact ⟨final, .next o15 (.next o16 run), complete⟩
  | true =>
    let a := write s x5 1
    have pc17 : s.pc = pcAt base 17 := pc
    have pc18 : a.pc = pcAt base 18 := nextPC 17 pc17
    have o17 := observeAt 17 index (initial := initial) (s := s) loaded running pc17 trivial
      (by change (s.pc, none) = _; rw [pc17]; rfl) (show effect 17 s = a from rfl)
    have kept' : Preserved initial a := by
      apply kept.trans
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro r h
      have neq : r ≠ 5#5 := fun eq => h (by simp [eq])
      simp [a, write, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, neq, Ne.symm neq]
    have result : a.readReg64 x5 = BitVec.ofNat 64 input.result := by
      change 1#64 = _
      simp [Input.result, answer]
    obtain ⟨final, run, complete⟩ := finishCommon base initial a input entry index pc18 ready kept' output result running
    exact ⟨final, .next o17 run, complete⟩

private theorem scan (base : Addr) (initial s : State) (input : Input)
    (entry : Entry base initial input) (i : Nat) (x y : UInt8) (xs ys : List UInt8)
    (inv : LoopInv base initial input i (x :: xs) (y :: ys) s) :
    ∃ compared,
      Retires (program base) (([5, 6, 7, 8].map (·, i)).map (eventAt base initial)) s compared ∧
      compared.pc = pcAt base 9 ∧ compared.mem = initial.mem ∧
      Preserved initial compared ∧ compared.status = .Running ∧
      compared.readReg64 .x0 = atByte (initial.readReg64 .x0) (i + 1) ∧
      compared.readReg64 x2 = atByte (initial.readReg64 x2) (i + 1) ∧
      compared.readReg64 x1 = BitVec.ofNat 64 input.left.length ∧
      compared.readReg64 x3 = BitVec.ofNat 64 input.right.length ∧
      compared.readReg64 x4 = BitVec.ofNat 64 (min xs.length ys.length + 1) ∧
      compared.readReg64 x7 = initial.readReg64 x4 ∧
      (!compared.pstate.c) = decide (x.toNat < y.toNat) ∧
      (compared.pstate.c && !compared.pstate.z) = decide (y.toNat < x.toNat) := by
  have lenL : input.left.length = i + xs.length + 1 := by
    have direct := congrArg List.length inv.leftDrop
    simp only [List.length_drop, List.length_cons] at direct
    omega
  have lenR : input.right.length = i + ys.length + 1 := by
    have direct := congrArg List.length inv.rightDrop
    simp only [List.length_drop, List.length_cons] at direct
    omega
  have il : i < input.left.length := by omega
  have ir : i < input.right.length := by omega
  have xl : input.left[i] = x := by
    have read := congrArg (fun l : List UInt8 => l[0]?) inv.leftDrop
    simpa [List.getElem?_drop, List.getElem?_eq_getElem il] using read
  have yr : input.right[i] = y := by
    have read := congrArg (fun l : List UInt8 => l[0]?) inv.rightDrop
    simpa [List.getElem?_drop, List.getElem?_eq_getElem ir] using read
  have remaining : s.readReg64 x4 = BitVec.ofNat 64 (min xs.length ys.length + 1) := by
    rw [inv.remaining, List.length_cons, List.length_cons, Nat.add_min_add_right]
  have good : min xs.length ys.length + 1 ≤ capacity := by
    have fits := input.leftFits
    have le := Nat.min_le_left xs.length ys.length
    omega
  have nonzero : s.readReg64 x4 ≠ 0#64 := by
    intro eq
    have n := congrArg BitVec.toNat (remaining.symm.trans eq)
    rw [wordNat good] at n
    change min xs.length ys.length + 1 = 0 at n
    omega
  let a := s.advancePC
  let b := write (a.writeReg64 .x0 (atByte (initial.readReg64 .x0) (i + 1))) x5 (x.toBitVec.setWidth 64)
  let c := write (b.writeReg64 x2 (atByte (initial.readReg64 x2) (i + 1))) x6 (y.toBitVec.setWidth 64)
  let compared := (c.setPState (cmp32 (x.toBitVec.setWidth 64) (y.toBitVec.setWidth 64))).advancePC
  have pc6 : a.pc = pcAt base 6 := nextPC 5 inv.pc
  have pc7 : b.pc = pcAt base 7 := nextPC 6 pc6
  have pc8 : c.pc = pcAt base 8 := nextPC 7 pc7
  have pc9 : compared.pc = pcAt base 9 := nextPC 8 pc8
  have loaded : HasImage base s.mem := inv.mem.symm ▸ entry.loaded
  have o5 := observeAt 5 i (initial := initial) (s := s) loaded inv.running inv.pc trivial
    (by change (s.pc, none) = _; rw [inv.pc]; rfl)
    (by change (if s.readReg64 x4 == 0 then s.setPC (s.pc + 32) else s.advancePC) = a;
        simp only [beq_iff_eq]; exact if_neg nonzero)
  have lData := entry.leftData ⟨i, il⟩
  have rData := entry.rightData ⟨i, ir⟩
  have leftByte : initial.mem.read8 (atByte (initial.readReg64 .x0) i) = x.toBitVec :=
    lData.2.trans (congrArg UInt8.toBitVec xl)
  have rightByte : initial.mem.read8 (atByte (initial.readReg64 x2) i) = y.toBitVec :=
    rData.2.trans (congrArg UInt8.toBitVec yr)
  have o6 := observeAt 6 i (initial := initial) (s := a) loaded inv.running pc6
    (by change s.mem.canRead (s.readReg64 .x0) 1 = true;
        rw [inv.mem, inv.leftCursor]; exact lData.1)
    (by change (a.pc, some (false, s.readReg64 .x0, 1)) = _;
        rw [pc6, inv.leftCursor]; rfl)
    (by change write (a.writeReg64 .x0 (s.readReg64 .x0 + 1)) x5
          ((s.mem.read8 (s.readReg64 .x0)).setWidth 64) = b;
        rw [inv.mem, inv.leftCursor, leftByte];
        simp [b, atByte, BitVec.ofNat_add, BitVec.add_assoc])
  have o7 := observeAt 7 i (initial := initial) (s := b) loaded inv.running pc7
    (by change s.mem.canRead (s.readReg64 x2) 1 = true;
        rw [inv.mem, inv.rightCursor]; exact rData.1)
    (by change (b.pc, some (false, s.readReg64 x2, 1)) = _;
        rw [pc7, inv.rightCursor]; rfl)
    (by change write (b.writeReg64 x2 (s.readReg64 x2 + 1)) x6
          ((s.mem.read8 (s.readReg64 x2)).setWidth 64) = c;
        rw [inv.mem, inv.rightCursor, rightByte];
        simp [c, atByte, BitVec.ofNat_add, BitVec.add_assoc])
  have o8 := observeAt 8 i (initial := initial) (s := c) loaded inv.running pc8 trivial
    (by change (c.pc, none) = _; rw [pc8]; rfl) (show effect 8 c = compared from rfl)
  have order := byteCompare x.toBitVec y.toBitVec
  refine ⟨compared, .next o5 (.next o6 (.next o7 (.next o8 (.done compared)))), pc9, inv.mem, ?_,
    inv.running, rfl, rfl, inv.leftLength, inv.rightLength, remaining, inv.output, order.1, order.2⟩
  apply inv.kept.trans
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro reg preserve
  have h0 : reg ≠ 0#5 := fun h => preserve (by simp [h])
  have h2 : reg ≠ 2#5 := fun h => preserve (by simp [h])
  have h5 : reg ≠ 5#5 := fun h => preserve (by simp [h])
  have h6 : reg ≠ 6#5 := fun h => preserve (by simp [h])
  simp [compared, c, b, a, write, State.advancePC, State.setPC, State.setPState,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    h0, h2, h5, h6, Ne.symm h0, Ne.symm h2, Ne.symm h5, Ne.symm h6]

private theorem exhausted (base : Addr) (initial s : State) (input : Input)
    (entry : Entry base initial input) (i : Nat) (left right : List UInt8)
    (inv : LoopInv base initial input i left right s) (remaining : s.readReg64 x4 = 0#64)
    (isLess : Bool) (byLength : decide (input.left.length < input.right.length) = isLess)
    (answer : less input.left input.right = isLess) :
    ∃ final, Retires (program base)
      ((([5, 13, 14] ++ finishSites isLess).map (·, i)).map (eventAt base initial)) s final ∧
      Finished initial final input := by
  let a := s.setPC (pcAt base 13)
  let b := (a.setPState (compareFlags (s.readReg64 x1) (s.readReg64 x3))).advancePC
  let c := b.setPC (pcAt base (if isLess then 17 else 15))
  have pc13 : a.pc = pcAt base 13 := rfl
  have pc14 : b.pc = pcAt base 14 := nextPC 13 pc13
  have loaded : HasImage base s.mem := inv.mem.symm ▸ entry.loaded
  have o5 := observeAt 5 i (initial := initial) (s := s) loaded inv.running inv.pc trivial
    (by change (s.pc, none) = _; rw [inv.pc]; rfl)
    (by change (if s.readReg64 x4 == 0 then s.setPC (s.pc + 32) else s.advancePC) = a;
        rw [remaining, inv.pc]; simp [a, atByte, BitVec.add_assoc])
  have o13 := observeAt 13 i (initial := initial) (s := a) loaded inv.running pc13 trivial
    (by change (a.pc, none) = _; rw [pc13]; rfl) (show effect 13 a = b from rfl)
  have order : (!(compareFlags (s.readReg64 x1) (s.readReg64 x3)).c) = isLess := by
    rw [branchCompare, inv.leftLength, inv.rightLength, wordNat input.leftFits, wordNat input.rightFits, byLength]
  have o14 := observeAt 14 i (initial := initial) (s := b) loaded inv.running pc14 trivial
    (by change (b.pc, none) = _; rw [pc14]; rfl)
    (by change (if !(compareFlags (s.readReg64 x1) (s.readReg64 x3)).c
          then b.setPC (b.pc + 12) else b.advancePC) = c;
        rw [order]; cases isLess
        · change b.setPC (b.pc + 4#64) = c
          rw [nextPC 14 pc14]; rfl
        · change b.setPC (b.pc + 12#64) = c
          rw [pc14]; simp [c, atByte, BitVec.add_assoc])
  obtain ⟨final, run, doneState⟩ := finish base initial c input entry i isLess
    rfl inv.mem ⟨inv.kept.lr, inv.kept.sp, inv.kept.ambient, inv.kept.gpr⟩ inv.output answer inv.running
  exact ⟨final, .next o5 (.next o13 (.next o14 run)), doneState⟩

private theorem loop (base : Addr) (initial : State) (input : Input) (entry : Entry base initial input)
    (left right : List UInt8) (i : Nat) (s : State)
    (inv : LoopInv base initial input i left right s) :
    ∃ final, Retires (program base) ((loopSites i left right).map (eventAt base initial)) s final ∧
      Finished initial final input := by
  induction left generalizing right i s with
  | nil =>
    have lenL := congrArg List.length inv.leftDrop
    have lenR := congrArg List.length inv.rightDrop
    simp only [List.length_drop] at lenL lenR
    change input.left.length - i = 0 at lenL
    have lBound := inv.leftIndex
    have rBound := inv.rightIndex
    cases right with
    | nil =>
      change input.right.length - i = 0 at lenR
      have finalOrder : ¬input.left.length < input.right.length := by omega
      exact exhausted base initial s input entry i [] [] inv inv.remaining false
        (by simp [finalOrder]) inv.result
    | cons y ys =>
      have finalOrder : input.left.length < input.right.length := by
        simp only [List.length_cons] at lenR
        omega
      exact exhausted base initial s input entry i [] (y :: ys) inv inv.remaining true
        (by simp [finalOrder]) inv.result
  | cons x xs ih =>
    cases right with
    | nil =>
      have lenL := congrArg List.length inv.leftDrop
      have lenR := congrArg List.length inv.rightDrop
      simp only [List.length_drop, List.length_cons] at lenL lenR
      change input.right.length - i = 0 at lenR
      have rBound := inv.rightIndex
      have finalOrder : ¬input.left.length < input.right.length := by omega
      have n : s.readReg64 x4 = 0#64 := by rw [inv.remaining]; simp
      exact exhausted base initial s input entry i (x :: xs) [] inv n false
        (by simp [finalOrder]) inv.result
    | cons y ys =>
      obtain ⟨c, run, pc9, mem, kept, running, leftPtr, rightPtr, leftLen, rightLen, rem, out,
        low, high⟩ := scan base initial s input entry i x y xs ys inv
      have loaded : HasImage base c.mem := mem.symm ▸ entry.loaded
      by_cases lt : x.toNat < y.toNat
      · let taken := c.setPC (pcAt base 17)
        have effect9 : effect 9 c = taken := by
          change (if !c.pstate.c then c.setPC (c.pc + 32) else c.advancePC) = taken
          rw [low, pc9]
          simp [lt, taken, atByte, BitVec.add_assoc]
        have o9 := observeAt 9 i (initial := initial) (s := c) loaded running pc9 trivial
          (by change (c.pc, none) = _; rw [pc9]; rfl) effect9
        have neq : x ≠ y := fun eq => (Nat.ne_of_lt lt) (congrArg UInt8.toNat eq)
        have output : less input.left input.right = true := by
          rw [inv.result]
          simp [less, lt, neq]
        obtain ⟨final, finishRun, doneState⟩ := finish base initial taken input entry i true
          rfl mem ⟨kept.lr, kept.sp, kept.ambient, kept.gpr⟩ out output running
        refine ⟨final, ?_, doneState⟩
        simpa [loopSites, lt] using run.trans (.next o9 finishRun)
      · let next := c.advancePC
        have pc10 : next.pc = pcAt base 10 := nextPC 9 pc9
        have o9 := observeAt 9 i (initial := initial) (s := c) loaded running pc9 trivial
          (by change (c.pc, none) = _; rw [pc9]; rfl)
          (by change (if !c.pstate.c then c.setPC (c.pc + 32) else c.advancePC) = next;
              rw [low]; simp [lt, next])
        by_cases gt : y.toNat < x.toNat
        · let taken := next.setPC (pcAt base 15)
          have o10 := observeAt 10 i (initial := initial) (s := next) loaded running pc10 trivial
            (by change (next.pc, none) = _; rw [pc10]; rfl)
            (by change (if c.pstate.c && !c.pstate.z then next.setPC (next.pc + 20) else next.advancePC) = taken;
                rw [high, pc10]; simp [gt, taken, atByte, BitVec.add_assoc])
          have neq : x ≠ y := fun eq => (Nat.ne_of_gt gt) (congrArg UInt8.toNat eq)
          have output : less input.left input.right = false := by
            rw [inv.result]
            simp [less, lt, neq]
          obtain ⟨final, finishRun, doneState⟩ := finish base initial taken input entry i false
            rfl mem ⟨kept.lr, kept.sp, kept.ambient, kept.gpr⟩ out output running
          refine ⟨final, ?_, doneState⟩
          simpa [loopSites, lt, gt] using run.trans (.next o9 (.next o10 finishRun))
        · let step11 := next.advancePC
          let step12 := write step11 x4 (BitVec.ofNat 64 (min xs.length ys.length))
          let again := step12.setPC (pcAt base 5)
          have pc11 : step11.pc = pcAt base 11 := nextPC 10 pc10
          have pc12 : step12.pc = pcAt base 12 := nextPC 11 pc11
          have o10 := observeAt 10 i (initial := initial) (s := next) loaded running pc10 trivial
            (by change (next.pc, none) = _; rw [pc10]; rfl)
            (by change (if c.pstate.c && !c.pstate.z then next.setPC (next.pc + 20) else next.advancePC) = step11;
                rw [high]; simp [gt, step11])
          have o11 := observeAt 11 i (initial := initial) (s := step11) loaded running pc11 trivial
            (by change (step11.pc, none) = _; rw [pc11]; rfl)
            (by change write step11 x4 (c.readReg64 x4 - 1) = step12;
                rw [rem, BitVec.ofNat_add]; change write step11 x4 (_ + 1#64 - 1#64) = step12; rw [BitVec.add_sub_cancel])
          have o12 := observeAt 12 i (initial := initial) (s := step12) loaded running pc12 trivial
            (by change (step12.pc, none) = _; rw [pc12]; rfl)
            (by change step12.setPC (step12.pc - 28) = again;
                rw [pc12]; simp [again, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc])
          have eq : x = y := UInt8.toNat_inj.mp (by omega)
          have preserved : Preserved initial again := by
            apply kept.trans
            refine ⟨rfl, rfl, rfl, ?_⟩
            intro reg h
            have neq : reg ≠ 4#5 := fun equal => h (by simp [equal])
            simp [again, step12, step11, next, write, State.advancePC, State.setPC,
              State.readReg64, State.writeReg64, RegFile.read, RegFile.write, neq, Ne.symm neq]
          have tailLeft : input.left.drop (i + 1) = xs := by
            rw [← List.drop_drop, inv.leftDrop]; rfl
          have tailRight : input.right.drop (i + 1) = ys := by
            rw [← List.drop_drop, inv.rightDrop]; rfl
          have advanceL : i + 1 ≤ input.left.length := by
            have d := congrArg List.length inv.leftDrop
            simp only [List.length_drop, List.length_cons] at d
            omega
          have advanceR : i + 1 ≤ input.right.length := by
            have d := congrArg List.length inv.rightDrop
            simp only [List.length_drop, List.length_cons] at d
            omega
          have sameResult : less input.left input.right = less xs ys := by
            rw [inv.result]
            simp [less, eq]
          have newInv : LoopInv base initial input (i + 1) xs ys again :=
            ⟨rfl, mem, running, preserved, tailLeft, tailRight, advanceL, advanceR, sameResult,
              leftPtr, rightPtr, leftLen, rightLen, rfl, out⟩
          obtain ⟨final, rest, doneState⟩ := ih ys (i + 1) again newInv
          refine ⟨final, ?_, doneState⟩
          simpa [loopSites, lt, gt, List.map_append] using
            run.trans (.next o9 (.next o10 (.next o11 (.next o12 rest))))

theorem executes (base : Addr) (s : State) (input : Input) (entry : Entry base s input) :
    ∃ final, Retires (program base) (callTrace base s input) s final ∧ Finished s final input := by
  obtain ⟨next, first, inv⟩ := init base s input entry
  obtain ⟨final, tail, complete⟩ := loop base s input entry input.left input.right 0 next inv
  exact ⟨final, by simpa only [callTrace, List.map_append] using first.trans tail, complete⟩

end Libp2p.IdLess.ARM64
