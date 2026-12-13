import Proofs.QuicNeedX86_64Steps
import Requirements.QuicNeedX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QuicNeed.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rsi v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rsi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem observeAt {base input output stack : Val} {s : Cpu} (i : Fin 27)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem compare_z (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).zf = (left == right) := by
  simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, show (0 : Val) + right = right from BitVec.zero_add right, beq_iff_eq]

private theorem retiresAt {base input output stack : Val} {s t final : Cpu} {events : List Event}
    (i : Fin 27) (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input output stack i.val)
    (evaluated : step instructions[i.val]! s = t) (tail : Retires base events t final) :
    Retires base (eventAt base input output stack i.val :: events) s final :=
  .next (evaluated ▸ observeAt i running fetched event) tail

private theorem pcAdd {p base : Val} {a b : Nat} (known : p = base + BitVec.ofNat 64 a) :
    p + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [known, BitVec.add_assoc, BitVec.ofNat_add]

private theorem streamRoom (w : Val) :
    (w <<< (4 : Nat)) + 64 = BitVec.ofNat 64 (64 + 16 * w.toNat) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.mul_comm, BitVec.add_comm]
  rfl

private theorem tagNat (word : Val) (n : Nat) (bound : n < 2 ^ 64) :
    word.toNat = n ↔ word = BitVec.ofNat 64 n := by
  constructor
  · intro tag
    exact (BitVec.ofNat_toNat 64 word).symm.trans (congrArg (BitVec.ofNat 64) tag)
  · intro tag
    rw [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

set_option linter.unusedSimpArgs false in
private theorem result_cases (s : Cpu) : result s =
    if kind s = 1 then size s
    else if kind s = 7 then (s.mem.readSize .q (s.regs.rdi + 24) <<< (4 : Nat)) + 64
    else if kind s = 2 then 0
    else if kind s = 3 ∨ kind s = 4 ∨ kind s = 5 then 16384
    else 1024 := by
  unfold result bytesNeeded
  split
  case h_1 =>
    rename_i h
    have tag : kind s = 1 := (tagNat _ 1 (by decide)).mp h
    simp [tag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case h_2 =>
    rename_i h
    have tag : kind s = 2 := (tagNat _ 2 (by decide)).mp h
    simp [tag]
  case h_3 =>
    rename_i h
    have tag : kind s = 3 := (tagNat _ 3 (by decide)).mp h
    simp [tag]
  case h_4 =>
    rename_i h
    have tag : kind s = 4 := (tagNat _ 4 (by decide)).mp h
    simp [tag]
  case h_5 =>
    rename_i h
    have tag : kind s = 5 := (tagNat _ 5 (by decide)).mp h
    simp [tag]
  case h_6 =>
    rename_i h
    have tag : kind s = 7 := (tagNat _ 7 (by decide)).mp h
    simpa [tag, count] using (streamRoom (s.mem.readSize .q (s.regs.rdi + 24))).symm
  case h_7 =>
    rename_i _ h1 h2 h3 h4 h5 h7
    have h1' : kind s ≠ 1 := fun eq => h1 ((tagNat _ 1 (by decide)).mpr eq)
    have h2' : kind s ≠ 2 := fun eq => h2 ((tagNat _ 2 (by decide)).mpr eq)
    have h3' : kind s ≠ 3 := fun eq => h3 ((tagNat _ 3 (by decide)).mpr eq)
    have h4' : kind s ≠ 4 := fun eq => h4 ((tagNat _ 4 (by decide)).mpr eq)
    have h5' : kind s ≠ 5 := fun eq => h5 ((tagNat _ 5 (by decide)).mpr eq)
    have h7' : kind s ≠ 7 := fun eq => h7 ((tagNat _ 7 (by decide)).mpr eq)
    simp only [h1', h7', h2', h3', h4', h5', false_or, if_false]
    rfl

private theorem nextBranch (t : Cpu) (c : Cc) (d : Val) (taken : Bool)
    (known : c.eval t.flags = taken) :
    branch t c d = t.setRip (t.rip + (2#64 + if taken then d else 0#64)) := by
  unfold branch
  rw [known, BitVec.add_assoc]
  rfl

private def Kept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ∉ ([.rax, .rsp, .rcx] : List GPR) →
    t.regs.get r = s.regs.get r

private theorem Kept.trans {s t u : Cpu} (a : Kept s t) (b : Kept t u) : Kept s u :=
  fun r keep => (b r keep).trans (a r keep)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeSend (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 1#64) :
    ∃ t, Retires base ([0, 1, 2, 3, 4].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 3 t3
  let t5 := effect 4 t4
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = false := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 10#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 2#64 = _
    exact pcAdd (a := 8) (b := 2) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 13#64 := by
    change t3.rip + 3#64 = _
    exact pcAdd (a := 10) (b := 3) pc3
  have e3 : step instructions[3]! t3 = t4 := by
    change step instructions[3] t3 = _
    apply instruction_effect 3 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc5 : t5.rip = base + 75#64 := by
    change t4.rip + 62#64 = _
    exact pcAdd (a := 13) (b := 62) pc4
  have e4 : step instructions[4]! t4 = t5 := by
    change step instructions[4] t4 = _
    apply instruction_effect 4 t4 entry.running
    · intro d hd
      have same : d = 62#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 75 (by decide)
    · intro invalid; cases invalid
  refine ⟨t5, ?_, pc5, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 3 (s := t3) entry.running
      (fetch_site base t3 3 (by decide) entry.loaded pc3) ?_ e3 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      change (_, [(false, s.regs.rdi + 0#64 + 0#64, 8)]) = _
      simp only [BitVec.add_zero]
      rfl
    refine retiresAt 4 (s := t4) entry.running
      (fetch_site base t4 4 (by decide) entry.loaded pc4) ?_ e4 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    exact .done t5
  · have answer : result s = size s := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeStream (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 7#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 7, 8, 9, 10].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 7 t5
  let t7 := effect 8 t6
  let t8 := effect 9 t7
  let t9 := effect 10 t8
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = false := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc5 : t5.rip = base + 21#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 2#64 = _
    exact pcAdd (a := 19) (b := 2) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 25#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 21) (b := 4) pc5
  have e7 : step instructions[7]! t5 = t6 := by
    change step instructions[7] t5 = _
    apply instruction_effect 7 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc7 : t7.rip = base + 29#64 := by
    change t6.rip + 4#64 = _
    exact pcAdd (a := 25) (b := 4) pc6
  have e8 : step instructions[8]! t6 = t7 := by
    change step instructions[8] t6 = _
    apply instruction_effect 8 t6 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 33#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 29) (b := 4) pc7
  have e9 : step instructions[9]! t7 = t8 := by
    change step instructions[9] t7 = _
    apply instruction_effect 9 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc9 : t9.rip = base + 75#64 := by
    change t8.rip + 42#64 = _
    exact pcAdd (a := 33) (b := 42) pc8
  have e10 : step instructions[10]! t8 = t9 := by
    change step instructions[10] t8 = _
    apply instruction_effect 10 t8 entry.running
    · intro d hd
      have same : d = 42#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 75 (by decide)
    · intro invalid; cases invalid
  refine ⟨t9, ?_, pc9, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 7 (s := t5) entry.running
      (fetch_site base t5 7 (by decide) entry.loaded pc5) ?_ e7 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      change (_, [(false, s.regs.rdi + 0#64 + 24#64, 8)]) = _
      simp only [BitVec.add_zero]
      rfl
    refine retiresAt 8 (s := t6) entry.running
      (fetch_site base t6 8 (by decide) entry.loaded pc6) ?_ e8 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 9 (s := t7) entry.running
      (fetch_site base t7 9 (by decide) entry.loaded pc7) ?_ e9 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 10 (s := t8) entry.running
      (fetch_site base t8 10 (by decide) entry.loaded pc8) ?_ e10 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    exact .done t9
  · have answer : result s = (s.mem.readSize .q (s.regs.rdi + 24) <<< (4 : Nat)) + 64 := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeWakeup (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 2#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 11, 12, 13, 14].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 11 t5
  let t7 := effect 12 t6
  let t8 := effect 13 t7
  let t9 := effect 14 t8
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = true := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc5 : t5.rip = base + 35#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 16#64 = _
    exact pcAdd (a := 19) (b := 16) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 39#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 35) (b := 4) pc5
  have e11 : step instructions[11]! t5 = t6 := by
    change step instructions[11] t5 = _
    apply instruction_effect 11 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test12 : Cc.eval .ne t6.flags = false := by
    change (!((Flags.sub .q (kind s) 2#64 t5.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc7 : t7.rip = base + 41#64 := by
    change (branch t6 .ne 4).rip = _
    rw [nextBranch _ _ _ _ test12]
    change t6.rip + 2#64 = _
    exact pcAdd (a := 39) (b := 2) pc6
  have e12 : step instructions[12]! t6 = t7 := by
    change step instructions[12] t6 = _
    apply instruction_effect 12 t6 entry.running
    · intro d hd
      have same : d = 6#64 := (Option.some.inj hd).symm
      rw [same, pc6, BitVec.add_assoc]
      exact entry.codeCanonical 45 (by decide)
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 43#64 := by
    change t7.rip + 2#64 = _
    exact pcAdd (a := 41) (b := 2) pc7
  have e13 : step instructions[13]! t7 = t8 := by
    change step instructions[13] t7 = _
    apply instruction_effect 13 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc9 : t9.rip = base + 75#64 := by
    change t8.rip + 32#64 = _
    exact pcAdd (a := 43) (b := 32) pc8
  have e14 : step instructions[14]! t8 = t9 := by
    change step instructions[14] t8 = _
    apply instruction_effect 14 t8 entry.running
    · intro d hd
      have same : d = 32#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 75 (by decide)
    · intro invalid; cases invalid
  refine ⟨t9, ?_, pc9, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 11 (s := t5) entry.running
      (fetch_site base t5 11 (by decide) entry.loaded pc5) ?_ e11 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      rfl
    refine retiresAt 12 (s := t6) entry.running
      (fetch_site base t6 12 (by decide) entry.loaded pc6) ?_ e12 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 13 (s := t7) entry.running
      (fetch_site base t7 13 (by decide) entry.loaded pc7) ?_ e13 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 14 (s := t8) entry.running
      (fetch_site base t8 14 (by decide) entry.loaded pc8) ?_ e14 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    exact .done t9
  · have answer : result s = 0 := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeConnected (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 3#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 11, 12, 15, 16, 23].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 11 t5
  let t7 := effect 12 t6
  let t8 := effect 15 t7
  let t9 := effect 16 t8
  let t10 := effect 23 t9
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = true := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc5 : t5.rip = base + 35#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 16#64 = _
    exact pcAdd (a := 19) (b := 16) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 39#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 35) (b := 4) pc5
  have e11 : step instructions[11]! t5 = t6 := by
    change step instructions[11] t5 = _
    apply instruction_effect 11 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test12 : Cc.eval .ne t6.flags = true := by
    change (!((Flags.sub .q (kind s) 2#64 t5.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc7 : t7.rip = base + 45#64 := by
    change (branch t6 .ne 4).rip = _
    rw [nextBranch _ _ _ _ test12]
    change t6.rip + 6#64 = _
    exact pcAdd (a := 39) (b := 6) pc6
  have e12 : step instructions[12]! t6 = t7 := by
    change step instructions[12] t6 = _
    apply instruction_effect 12 t6 entry.running
    · intro d hd
      have same : d = 6#64 := (Option.some.inj hd).symm
      rw [same, pc6, BitVec.add_assoc]
      exact entry.codeCanonical 45 (by decide)
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 49#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 45) (b := 4) pc7
  have e15 : step instructions[15]! t7 = t8 := by
    change step instructions[15] t7 = _
    apply instruction_effect 15 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test16 : Cc.eval .e t8.flags = true := by
    change (((Flags.sub .q (kind s) 3#64 t7.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc9 : t9.rip = base + 70#64 := by
    change (branch t8 .e 19).rip = _
    rw [nextBranch _ _ _ _ test16]
    change t8.rip + 21#64 = _
    exact pcAdd (a := 49) (b := 21) pc8
  have e16 : step instructions[16]! t8 = t9 := by
    change step instructions[16] t8 = _
    apply instruction_effect 16 t8 entry.running
    · intro d hd
      have same : d = 21#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc10 : t10.rip = base + 75#64 := by
    change t9.rip + 5#64 = _
    exact pcAdd (a := 70) (b := 5) pc9
  have e23 : step instructions[23]! t9 = t10 := by
    change step instructions[23] t9 = _
    apply instruction_effect 23 t9 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  refine ⟨t10, ?_, pc10, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 11 (s := t5) entry.running
      (fetch_site base t5 11 (by decide) entry.loaded pc5) ?_ e11 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      rfl
    refine retiresAt 12 (s := t6) entry.running
      (fetch_site base t6 12 (by decide) entry.loaded pc6) ?_ e12 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 15 (s := t7) entry.running
      (fetch_site base t7 15 (by decide) entry.loaded pc7) ?_ e15 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 16 (s := t8) entry.running
      (fetch_site base t8 16 (by decide) entry.loaded pc8) ?_ e16 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    refine retiresAt 23 (s := t9) entry.running
      (fetch_site base t9 23 (by decide) entry.loaded pc9) ?_ e23 ?_
    · change (t9.rip, _) = _
      rw [pc9]
      rfl
    exact .done t10
  · have answer : result s = 16384 := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeDialFailed (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 4#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 23].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 11 t5
  let t7 := effect 12 t6
  let t8 := effect 15 t7
  let t9 := effect 16 t8
  let t10 := effect 17 t9
  let t11 := effect 18 t10
  let t12 := effect 23 t11
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = true := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc5 : t5.rip = base + 35#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 16#64 = _
    exact pcAdd (a := 19) (b := 16) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 39#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 35) (b := 4) pc5
  have e11 : step instructions[11]! t5 = t6 := by
    change step instructions[11] t5 = _
    apply instruction_effect 11 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test12 : Cc.eval .ne t6.flags = true := by
    change (!((Flags.sub .q (kind s) 2#64 t5.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc7 : t7.rip = base + 45#64 := by
    change (branch t6 .ne 4).rip = _
    rw [nextBranch _ _ _ _ test12]
    change t6.rip + 6#64 = _
    exact pcAdd (a := 39) (b := 6) pc6
  have e12 : step instructions[12]! t6 = t7 := by
    change step instructions[12] t6 = _
    apply instruction_effect 12 t6 entry.running
    · intro d hd
      have same : d = 6#64 := (Option.some.inj hd).symm
      rw [same, pc6, BitVec.add_assoc]
      exact entry.codeCanonical 45 (by decide)
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 49#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 45) (b := 4) pc7
  have e15 : step instructions[15]! t7 = t8 := by
    change step instructions[15] t7 = _
    apply instruction_effect 15 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test16 : Cc.eval .e t8.flags = false := by
    change (((Flags.sub .q (kind s) 3#64 t7.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc9 : t9.rip = base + 51#64 := by
    change (branch t8 .e 19).rip = _
    rw [nextBranch _ _ _ _ test16]
    change t8.rip + 2#64 = _
    exact pcAdd (a := 49) (b := 2) pc8
  have e16 : step instructions[16]! t8 = t9 := by
    change step instructions[16] t8 = _
    apply instruction_effect 16 t8 entry.running
    · intro d hd
      have same : d = 21#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc10 : t10.rip = base + 55#64 := by
    change t9.rip + 4#64 = _
    exact pcAdd (a := 51) (b := 4) pc9
  have e17 : step instructions[17]! t9 = t10 := by
    change step instructions[17] t9 = _
    apply instruction_effect 17 t9 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test18 : Cc.eval .e t10.flags = true := by
    change (((Flags.sub .q (kind s) 4#64 t9.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc11 : t11.rip = base + 70#64 := by
    change (branch t10 .e 13).rip = _
    rw [nextBranch _ _ _ _ test18]
    change t10.rip + 15#64 = _
    exact pcAdd (a := 55) (b := 15) pc10
  have e18 : step instructions[18]! t10 = t11 := by
    change step instructions[18] t10 = _
    apply instruction_effect 18 t10 entry.running
    · intro d hd
      have same : d = 15#64 := (Option.some.inj hd).symm
      rw [same, pc10, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc12 : t12.rip = base + 75#64 := by
    change t11.rip + 5#64 = _
    exact pcAdd (a := 70) (b := 5) pc11
  have e23 : step instructions[23]! t11 = t12 := by
    change step instructions[23] t11 = _
    apply instruction_effect 23 t11 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  refine ⟨t12, ?_, pc12, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 11 (s := t5) entry.running
      (fetch_site base t5 11 (by decide) entry.loaded pc5) ?_ e11 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      rfl
    refine retiresAt 12 (s := t6) entry.running
      (fetch_site base t6 12 (by decide) entry.loaded pc6) ?_ e12 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 15 (s := t7) entry.running
      (fetch_site base t7 15 (by decide) entry.loaded pc7) ?_ e15 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 16 (s := t8) entry.running
      (fetch_site base t8 16 (by decide) entry.loaded pc8) ?_ e16 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    refine retiresAt 17 (s := t9) entry.running
      (fetch_site base t9 17 (by decide) entry.loaded pc9) ?_ e17 ?_
    · change (t9.rip, _) = _
      rw [pc9]
      rfl
    refine retiresAt 18 (s := t10) entry.running
      (fetch_site base t10 18 (by decide) entry.loaded pc10) ?_ e18 ?_
    · change (t10.rip, _) = _
      rw [pc10]
      rfl
    refine retiresAt 23 (s := t11) entry.running
      (fetch_site base t11 23 (by decide) entry.loaded pc11) ?_ e23 ?_
    · change (t11.rip, _) = _
      rw [pc11]
      rfl
    exact .done t12
  · have answer : result s = 16384 := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeClosed (base : Val) (s : Cpu) (entry : Entry base s)
    (tag : kind s = 5#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 23].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 11 t5
  let t7 := effect 12 t6
  let t8 := effect 15 t7
  let t9 := effect 16 t8
  let t10 := effect 17 t9
  let t11 := effect 18 t10
  let t12 := effect 19 t11
  let t13 := effect 20 t12
  let t14 := effect 23 t13
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = true := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc5 : t5.rip = base + 35#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 16#64 = _
    exact pcAdd (a := 19) (b := 16) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 39#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 35) (b := 4) pc5
  have e11 : step instructions[11]! t5 = t6 := by
    change step instructions[11] t5 = _
    apply instruction_effect 11 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test12 : Cc.eval .ne t6.flags = true := by
    change (!((Flags.sub .q (kind s) 2#64 t5.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc7 : t7.rip = base + 45#64 := by
    change (branch t6 .ne 4).rip = _
    rw [nextBranch _ _ _ _ test12]
    change t6.rip + 6#64 = _
    exact pcAdd (a := 39) (b := 6) pc6
  have e12 : step instructions[12]! t6 = t7 := by
    change step instructions[12] t6 = _
    apply instruction_effect 12 t6 entry.running
    · intro d hd
      have same : d = 6#64 := (Option.some.inj hd).symm
      rw [same, pc6, BitVec.add_assoc]
      exact entry.codeCanonical 45 (by decide)
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 49#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 45) (b := 4) pc7
  have e15 : step instructions[15]! t7 = t8 := by
    change step instructions[15] t7 = _
    apply instruction_effect 15 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test16 : Cc.eval .e t8.flags = false := by
    change (((Flags.sub .q (kind s) 3#64 t7.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc9 : t9.rip = base + 51#64 := by
    change (branch t8 .e 19).rip = _
    rw [nextBranch _ _ _ _ test16]
    change t8.rip + 2#64 = _
    exact pcAdd (a := 49) (b := 2) pc8
  have e16 : step instructions[16]! t8 = t9 := by
    change step instructions[16] t8 = _
    apply instruction_effect 16 t8 entry.running
    · intro d hd
      have same : d = 21#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc10 : t10.rip = base + 55#64 := by
    change t9.rip + 4#64 = _
    exact pcAdd (a := 51) (b := 4) pc9
  have e17 : step instructions[17]! t9 = t10 := by
    change step instructions[17] t9 = _
    apply instruction_effect 17 t9 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test18 : Cc.eval .e t10.flags = false := by
    change (((Flags.sub .q (kind s) 4#64 t9.flags).zf)) = false
    rw [compare_z]
    rw [tag]
    rfl
  have pc11 : t11.rip = base + 57#64 := by
    change (branch t10 .e 13).rip = _
    rw [nextBranch _ _ _ _ test18]
    change t10.rip + 2#64 = _
    exact pcAdd (a := 55) (b := 2) pc10
  have e18 : step instructions[18]! t10 = t11 := by
    change step instructions[18] t10 = _
    apply instruction_effect 18 t10 entry.running
    · intro d hd
      have same : d = 15#64 := (Option.some.inj hd).symm
      rw [same, pc10, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc12 : t12.rip = base + 61#64 := by
    change t11.rip + 4#64 = _
    exact pcAdd (a := 57) (b := 4) pc11
  have e19 : step instructions[19]! t11 = t12 := by
    change step instructions[19] t11 = _
    apply instruction_effect 19 t11 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test20 : Cc.eval .e t12.flags = true := by
    change (((Flags.sub .q (kind s) 5#64 t11.flags).zf)) = true
    rw [compare_z]
    rw [tag]
    rfl
  have pc13 : t13.rip = base + 70#64 := by
    change (branch t12 .e 7).rip = _
    rw [nextBranch _ _ _ _ test20]
    change t12.rip + 9#64 = _
    exact pcAdd (a := 61) (b := 9) pc12
  have e20 : step instructions[20]! t12 = t13 := by
    change step instructions[20] t12 = _
    apply instruction_effect 20 t12 entry.running
    · intro d hd
      have same : d = 9#64 := (Option.some.inj hd).symm
      rw [same, pc12, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc14 : t14.rip = base + 75#64 := by
    change t13.rip + 5#64 = _
    exact pcAdd (a := 70) (b := 5) pc13
  have e23 : step instructions[23]! t13 = t14 := by
    change step instructions[23] t13 = _
    apply instruction_effect 23 t13 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  refine ⟨t14, ?_, pc14, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 11 (s := t5) entry.running
      (fetch_site base t5 11 (by decide) entry.loaded pc5) ?_ e11 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      rfl
    refine retiresAt 12 (s := t6) entry.running
      (fetch_site base t6 12 (by decide) entry.loaded pc6) ?_ e12 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 15 (s := t7) entry.running
      (fetch_site base t7 15 (by decide) entry.loaded pc7) ?_ e15 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 16 (s := t8) entry.running
      (fetch_site base t8 16 (by decide) entry.loaded pc8) ?_ e16 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    refine retiresAt 17 (s := t9) entry.running
      (fetch_site base t9 17 (by decide) entry.loaded pc9) ?_ e17 ?_
    · change (t9.rip, _) = _
      rw [pc9]
      rfl
    refine retiresAt 18 (s := t10) entry.running
      (fetch_site base t10 18 (by decide) entry.loaded pc10) ?_ e18 ?_
    · change (t10.rip, _) = _
      rw [pc10]
      rfl
    refine retiresAt 19 (s := t11) entry.running
      (fetch_site base t11 19 (by decide) entry.loaded pc11) ?_ e19 ?_
    · change (t11.rip, _) = _
      rw [pc11]
      rfl
    refine retiresAt 20 (s := t12) entry.running
      (fetch_site base t12 20 (by decide) entry.loaded pc12) ?_ e20 ?_
    · change (t12.rip, _) = _
      rw [pc12]
      rfl
    refine retiresAt 23 (s := t13) entry.running
      (fetch_site base t13 23 (by decide) entry.loaded pc13) ?_ e23 ?_
    · change (t13.rip, _) = _
      rw [pc13]
      rfl
    exact .done t14
  · have answer : result s = 16384 := by simp [result_cases, tag]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem computeRemaining (base : Val) (s : Cpu) (entry : Entry base s)
    (not1 : kind s ≠ 1#64) (not2 : kind s ≠ 2#64) (not3 : kind s ≠ 3#64) (not4 : kind s ≠ 4#64) (not5 : kind s ≠ 5#64) (not7 : kind s ≠ 7#64) :
    ∃ t, Retires base ([0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 75#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = result s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let t0 := s
  let t1 := effect 0 t0
  let t2 := effect 1 t1
  let t3 := effect 2 t2
  let t4 := effect 5 t3
  let t5 := effect 6 t4
  let t6 := effect 11 t5
  let t7 := effect 12 t6
  let t8 := effect 15 t7
  let t9 := effect 16 t8
  let t10 := effect 17 t9
  let t11 := effect 18 t10
  let t12 := effect 19 t11
  let t13 := effect 20 t12
  let t14 := effect 21 t13
  let t15 := effect 22 t14
  have pc0 : t0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact entry.pc
  have pc1 : t1.rip = base + 4#64 := by
    change t0.rip + 4#64 = _
    exact pcAdd (a := 0) (b := 4) pc0
  have e0 : step instructions[0]! t0 = t1 := by
    change step instructions[0] t0 = _
    apply instruction_effect 0 t0 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc2 : t2.rip = base + 8#64 := by
    change t1.rip + 4#64 = _
    exact pcAdd (a := 4) (b := 4) pc1
  have e1 : step instructions[1]! t1 = t2 := by
    change step instructions[1] t1 = _
    apply instruction_effect 1 t1 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test2 : Cc.eval .ne t2.flags = true := by
    change (!((Flags.sub .q (kind s) 1#64 t1.flags).zf)) = true
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not1]
    rfl
  have pc3 : t3.rip = base + 15#64 := by
    change (branch t2 .ne 5).rip = _
    rw [nextBranch _ _ _ _ test2]
    change t2.rip + 7#64 = _
    exact pcAdd (a := 8) (b := 7) pc2
  have e2 : step instructions[2]! t2 = t3 := by
    change step instructions[2] t2 = _
    apply instruction_effect 2 t2 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc2, BitVec.add_assoc]
      exact entry.codeCanonical 15 (by decide)
    · intro invalid; cases invalid
  have pc4 : t4.rip = base + 19#64 := by
    change t3.rip + 4#64 = _
    exact pcAdd (a := 15) (b := 4) pc3
  have e5 : step instructions[5]! t3 = t4 := by
    change step instructions[5] t3 = _
    apply instruction_effect 5 t3 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test6 : Cc.eval .ne t4.flags = true := by
    change (!((Flags.sub .q (kind s) 7#64 t3.flags).zf)) = true
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not7]
    rfl
  have pc5 : t5.rip = base + 35#64 := by
    change (branch t4 .ne 14).rip = _
    rw [nextBranch _ _ _ _ test6]
    change t4.rip + 16#64 = _
    exact pcAdd (a := 19) (b := 16) pc4
  have e6 : step instructions[6]! t4 = t5 := by
    change step instructions[6] t4 = _
    apply instruction_effect 6 t4 entry.running
    · intro d hd
      have same : d = 16#64 := (Option.some.inj hd).symm
      rw [same, pc4, BitVec.add_assoc]
      exact entry.codeCanonical 35 (by decide)
    · intro invalid; cases invalid
  have pc6 : t6.rip = base + 39#64 := by
    change t5.rip + 4#64 = _
    exact pcAdd (a := 35) (b := 4) pc5
  have e11 : step instructions[11]! t5 = t6 := by
    change step instructions[11] t5 = _
    apply instruction_effect 11 t5 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test12 : Cc.eval .ne t6.flags = true := by
    change (!((Flags.sub .q (kind s) 2#64 t5.flags).zf)) = true
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not2]
    rfl
  have pc7 : t7.rip = base + 45#64 := by
    change (branch t6 .ne 4).rip = _
    rw [nextBranch _ _ _ _ test12]
    change t6.rip + 6#64 = _
    exact pcAdd (a := 39) (b := 6) pc6
  have e12 : step instructions[12]! t6 = t7 := by
    change step instructions[12] t6 = _
    apply instruction_effect 12 t6 entry.running
    · intro d hd
      have same : d = 6#64 := (Option.some.inj hd).symm
      rw [same, pc6, BitVec.add_assoc]
      exact entry.codeCanonical 45 (by decide)
    · intro invalid; cases invalid
  have pc8 : t8.rip = base + 49#64 := by
    change t7.rip + 4#64 = _
    exact pcAdd (a := 45) (b := 4) pc7
  have e15 : step instructions[15]! t7 = t8 := by
    change step instructions[15] t7 = _
    apply instruction_effect 15 t7 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test16 : Cc.eval .e t8.flags = false := by
    change (((Flags.sub .q (kind s) 3#64 t7.flags).zf)) = false
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not3]
  have pc9 : t9.rip = base + 51#64 := by
    change (branch t8 .e 19).rip = _
    rw [nextBranch _ _ _ _ test16]
    change t8.rip + 2#64 = _
    exact pcAdd (a := 49) (b := 2) pc8
  have e16 : step instructions[16]! t8 = t9 := by
    change step instructions[16] t8 = _
    apply instruction_effect 16 t8 entry.running
    · intro d hd
      have same : d = 21#64 := (Option.some.inj hd).symm
      rw [same, pc8, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc10 : t10.rip = base + 55#64 := by
    change t9.rip + 4#64 = _
    exact pcAdd (a := 51) (b := 4) pc9
  have e17 : step instructions[17]! t9 = t10 := by
    change step instructions[17] t9 = _
    apply instruction_effect 17 t9 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test18 : Cc.eval .e t10.flags = false := by
    change (((Flags.sub .q (kind s) 4#64 t9.flags).zf)) = false
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not4]
  have pc11 : t11.rip = base + 57#64 := by
    change (branch t10 .e 13).rip = _
    rw [nextBranch _ _ _ _ test18]
    change t10.rip + 2#64 = _
    exact pcAdd (a := 55) (b := 2) pc10
  have e18 : step instructions[18]! t10 = t11 := by
    change step instructions[18] t10 = _
    apply instruction_effect 18 t10 entry.running
    · intro d hd
      have same : d = 15#64 := (Option.some.inj hd).symm
      rw [same, pc10, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc12 : t12.rip = base + 61#64 := by
    change t11.rip + 4#64 = _
    exact pcAdd (a := 57) (b := 4) pc11
  have e19 : step instructions[19]! t11 = t12 := by
    change step instructions[19] t11 = _
    apply instruction_effect 19 t11 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have test20 : Cc.eval .e t12.flags = false := by
    change (((Flags.sub .q (kind s) 5#64 t11.flags).zf)) = false
    rw [compare_z]
    rw [beq_eq_false_iff_ne.mpr not5]
  have pc13 : t13.rip = base + 63#64 := by
    change (branch t12 .e 7).rip = _
    rw [nextBranch _ _ _ _ test20]
    change t12.rip + 2#64 = _
    exact pcAdd (a := 61) (b := 2) pc12
  have e20 : step instructions[20]! t12 = t13 := by
    change step instructions[20] t12 = _
    apply instruction_effect 20 t12 entry.running
    · intro d hd
      have same : d = 9#64 := (Option.some.inj hd).symm
      rw [same, pc12, BitVec.add_assoc]
      exact entry.codeCanonical 70 (by decide)
    · intro invalid; cases invalid
  have pc14 : t14.rip = base + 68#64 := by
    change t13.rip + 5#64 = _
    exact pcAdd (a := 63) (b := 5) pc13
  have e21 : step instructions[21]! t13 = t14 := by
    change step instructions[21] t13 = _
    apply instruction_effect 21 t13 entry.running
    · intro d hd; cases hd
    · intro invalid; cases invalid
  have pc15 : t15.rip = base + 75#64 := by
    change t14.rip + 7#64 = _
    exact pcAdd (a := 68) (b := 7) pc14
  have e22 : step instructions[22]! t14 = t15 := by
    change step instructions[22] t14 = _
    apply instruction_effect 22 t14 entry.running
    · intro d hd
      have same : d = 7#64 := (Option.some.inj hd).symm
      rw [same, pc14, BitVec.add_assoc]
      exact entry.codeCanonical 75 (by decide)
    · intro invalid; cases invalid
  refine ⟨t15, ?_, pc15, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
    refine retiresAt 0 (s := t0) entry.running
      (fetch_site base t0 0 (by decide) entry.loaded pc0) ?_ e0 ?_
    · change (t0.rip, _) = _
      rw [pc0]
      change (_, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
      simp only [BitVec.add_zero]
      simp [eventAt, offsets, BitVec.add_zero] <;> rfl
    refine retiresAt 1 (s := t1) entry.running
      (fetch_site base t1 1 (by decide) entry.loaded pc1) ?_ e1 ?_
    · change (t1.rip, _) = _
      rw [pc1]
      rfl
    refine retiresAt 2 (s := t2) entry.running
      (fetch_site base t2 2 (by decide) entry.loaded pc2) ?_ e2 ?_
    · change (t2.rip, _) = _
      rw [pc2]
      rfl
    refine retiresAt 5 (s := t3) entry.running
      (fetch_site base t3 5 (by decide) entry.loaded pc3) ?_ e5 ?_
    · change (t3.rip, _) = _
      rw [pc3]
      rfl
    refine retiresAt 6 (s := t4) entry.running
      (fetch_site base t4 6 (by decide) entry.loaded pc4) ?_ e6 ?_
    · change (t4.rip, _) = _
      rw [pc4]
      rfl
    refine retiresAt 11 (s := t5) entry.running
      (fetch_site base t5 11 (by decide) entry.loaded pc5) ?_ e11 ?_
    · change (t5.rip, _) = _
      rw [pc5]
      rfl
    refine retiresAt 12 (s := t6) entry.running
      (fetch_site base t6 12 (by decide) entry.loaded pc6) ?_ e12 ?_
    · change (t6.rip, _) = _
      rw [pc6]
      rfl
    refine retiresAt 15 (s := t7) entry.running
      (fetch_site base t7 15 (by decide) entry.loaded pc7) ?_ e15 ?_
    · change (t7.rip, _) = _
      rw [pc7]
      rfl
    refine retiresAt 16 (s := t8) entry.running
      (fetch_site base t8 16 (by decide) entry.loaded pc8) ?_ e16 ?_
    · change (t8.rip, _) = _
      rw [pc8]
      rfl
    refine retiresAt 17 (s := t9) entry.running
      (fetch_site base t9 17 (by decide) entry.loaded pc9) ?_ e17 ?_
    · change (t9.rip, _) = _
      rw [pc9]
      rfl
    refine retiresAt 18 (s := t10) entry.running
      (fetch_site base t10 18 (by decide) entry.loaded pc10) ?_ e18 ?_
    · change (t10.rip, _) = _
      rw [pc10]
      rfl
    refine retiresAt 19 (s := t11) entry.running
      (fetch_site base t11 19 (by decide) entry.loaded pc11) ?_ e19 ?_
    · change (t11.rip, _) = _
      rw [pc11]
      rfl
    refine retiresAt 20 (s := t12) entry.running
      (fetch_site base t12 20 (by decide) entry.loaded pc12) ?_ e20 ?_
    · change (t12.rip, _) = _
      rw [pc12]
      rfl
    refine retiresAt 21 (s := t13) entry.running
      (fetch_site base t13 21 (by decide) entry.loaded pc13) ?_ e21 ?_
    · change (t13.rip, _) = _
      rw [pc13]
      rfl
    refine retiresAt 22 (s := t14) entry.running
      (fetch_site base t14 22 (by decide) entry.loaded pc14) ?_ e22 ?_
    · change (t14.rip, _) = _
      rw [pc14]
      rfl
    exact .done t15
  · have answer : result s = 1024 := by simp [result_cases, not1, not2, not3, not4, not5, not7]
    exact answer.symm
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 8192 in
private theorem finish (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc24 : t.rip = base + 75#64) (running : t.ms = none) (memory : t.mem = s.mem)
    (rounded : t.regs.rax = result s) (stack : t.regs.rsp = s.regs.rsp)
    (output : t.regs.rsi = s.regs.rsi) :
    ∃ u, Retires base ([24, 25, 26].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) t u ∧
      u.regs.rax = 0 ∧ u.rip = s.mem.readSize .q s.regs.rsp ∧ u.regs.rsp = s.regs.rsp + 8 ∧
      u.ms = none ∧ u.mem = referenceMemory s ∧ Kept t u ∧
      ambient u = ambient t ∧ u.oracle.bits = t.oracle.bits := by
  let a24 := t
  let a25 := effect 24 a24
  let a26 := effect 25 a25
  let a27 := effect 26 a26
  let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
  have loadedBefore : ImageLoaded base t.mem := memory.symm ▸ entry.loaded
  have mem : a25.mem = referenceMemory s := by
    change t.mem.writeSize .q t.regs.rsi t.regs.rax = _
    rw [memory, output]
    exact congrArg (s.mem.writeSize .q s.regs.rsi) rounded
  have loaded : ImageLoaded base a25.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : a26.mem.readSize .q a26.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a25.mem.readSize .q t.regs.rsp = _
    rw [mem, stack]
    exact writeLeavesReturn base s entry _
  have pc25 : a25.rip = base + 78#64 := by
    change a24.rip + 3#64 = _
    rw [pc24, BitVec.add_assoc]
    rfl
  have pc26 : a26.rip = base + 80#64 := by
    change a25.rip + 2#64 = _
    rw [pc25, BitVec.add_assoc]
    rfl
  have f24 := fetch_site base a24 24 (by decide) loadedBefore pc24
  have h24 : step instructions[24]! a24 = a25 :=
    instruction_effect 24 a24 running (fun _ invalid => nomatch invalid) (fun bad => False.elim ((by decide : (24 : Nat) ≠ 26) bad))
  have o24 : ObservedStep base a24 a25 (event 24) := by
    rw [← h24]
    apply observeAt 24 (s := a24) running f24
    change (a24.rip, [(true, t.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc24, output]
    simp [eventAt, offsets, BitVec.add_zero] <;> rfl
  have f25 := fetch_site base a25 25 (by decide) loaded pc25
  have h25 : step instructions[25]! a25 = a26 := instruction_effect 25 a25 running (fun _ invalid => nomatch invalid) (fun bad => False.elim ((by decide : (25 : Nat) ≠ 26) bad))
  have o25 : ObservedStep base a25 a26 (event 25) := by
    rw [← h25]
    apply observeAt 25 (s := a25) running f25
    change (a25.rip, []) = _
    rw [pc25]
    simp [eventAt, offsets] <;> rfl
  have f26 := fetch_site base a26 26 (by decide) loaded pc26
  have h26 : step instructions[26]! a26 = a27 := instruction_effect 26 a26 running (fun _ invalid => nomatch invalid) (fun _ => ret.symm ▸ entry.returnCanonical)
  have o26 : ObservedStep base a26 a27 (event 26) := by
    rw [← h26]
    apply observeAt 26 (s := a26) running f26
    change (a26.rip, [(false, t.regs.rsp, 8)]) = _
    rw [pc26, stack]
    simp [eventAt, offsets] <;> rfl
  refine ⟨a27, ?_, rfl, ret, congrArg (· + 8) stack, running, mem, ?_, rfl, rfl⟩
  · exact .next o24 <| .next o25 <| .next o26 <| .done _
  · intro r kept
    cases r <;> first | rfl | simp_all

private theorem append_retires {base : Val} {s t u : Cpu} {head tail : List Event}
    (a : Retires base head s t) (b : Retires base tail t u) :
    Retires base (head ++ tail) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem finishPath {base : Val} {s t : Cpu} {sites : List Nat} (entry : Entry base s)
    (pathEq : path (kind s) = sites ++ [24, 25, 26])
    (front : Retires base (sites.map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t)
    (pc : t.rip = base + 75#64) (running : t.ms = none) (memory : t.mem = s.mem)
    (rounded : t.regs.rax = result s) (stack : t.regs.rsp = s.regs.rsp) (output : t.regs.rsi = s.regs.rsi)
    (kept : Kept s t) (frame : ambient t = ambient s) (bits : t.oracle.bits = s.oracle.bits) :
    ∃ final, Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      Kept s final ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  obtain ⟨final, tail, zero, ret, sp, running, mem, keepTail, frameTail, bitsTail⟩ :=
    finish base s t entry pc running memory rounded stack output
  refine ⟨final, ?_, zero, ret, sp, running, mem, kept.trans keepTail,
    frameTail.trans frame, bitsTail.trans bits⟩
  simp only [callTrace, pathEq, List.map_append]
  exact append_retires front tail

set_option linter.unusedSimpArgs false in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      Kept s final ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  by_cases tag1 : kind s = 1#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeSend base s entry tag1
    exact finishPath entry (by simp [path, tag1]) run pc running mem result sp out kept frame bits
  by_cases tag7 : kind s = 7#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeStream base s entry tag7
    exact finishPath entry (by simp [path, tag1, tag7]) run pc running mem result sp out kept frame bits
  by_cases tag2 : kind s = 2#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeWakeup base s entry tag2
    exact finishPath entry (by simp [path, tag1, tag7, tag2]) run pc running mem result sp out kept frame bits
  by_cases tag3 : kind s = 3#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeConnected base s entry tag3
    exact finishPath entry (by simp [path, tag1, tag7, tag2, tag3]) run pc running mem result sp out kept frame bits
  by_cases tag4 : kind s = 4#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeDialFailed base s entry tag4
    exact finishPath entry (by simp [path, tag1, tag7, tag2, tag3, tag4]) run pc running mem result sp out kept frame bits
  by_cases tag5 : kind s = 5#64
  · obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
      computeClosed base s entry tag5
    exact finishPath entry (by simp [path, tag1, tag7, tag2, tag3, tag4, tag5]) run pc running mem result sp out kept frame bits
  obtain ⟨mid, run, pc, running, mem, result, sp, out, kept, frame, bits⟩ :=
    computeRemaining base s entry tag1 tag2 tag3 tag4 tag5 tag7
  exact finishPath entry (by simp [path, tag1, tag7, tag2, tag3, tag4, tag5]) run pc running mem result sp out kept frame bits

end Libp2p.QuicNeed.X86_64
