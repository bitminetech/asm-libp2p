import Proofs.ShellAddressX86_64Steps
import Proofs.QConnOfX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QConnOf.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 0

private theorem observeAt {base : Val} {initial s t : Cpu} {b : Lookup} (i : Fin 23)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (validReturn : i.val = 22 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (event : observation s instructions[i.val] = eventAt base initial b i.val)
    (transition : effect i s = t) :
    ObservedStep base s t (eventAt base initial b i.val) := by
  rw [← transition, ← instruction_effect i s running validReturn, ← event]
  exact .exec i running (by
    simpa only [getElem!_pos instructions i.val i.isLt] using fetch_site base s i.val i.isLt loaded pc)

private theorem image_transport {base : Val} {m n : Mem} (loaded : ImageLoaded base m)
    (same : ∀ i < image.length, n.read (base + BitVec.ofNat 64 i) = m.read (base + BitVec.ofNat 64 i)) :
    ImageLoaded base n := by
  have img : memoryImage base n = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [same i (List.mem_range.mp member)]
  unfold ImageLoaded
  rw [img]
  exact loaded

private theorem equality_flag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private theorem cc_phase (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .d a b f) = decide (a.setWidth 32 = b.setWidth 32) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellAddress.X86_64.dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  have lower (x y : Val) : (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    have hi := x.isLt
    have lo := y.isLt
    change ((2^64 - y.toNat + x.toNat) % 2^64) % 2^32 =
      (2^32 - y.toNat % 2^32 + x.toNat % 2^32) % 2^32
    omega
  rw [lower]
  constructor
  · intro zero
    have narrow := congrArg (fun x : Val => x.setWidth 32) zero
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] at narrow
    simpa [BitVec.sub_eq_iff_eq_add] using narrow
  · intro equal
    rw [equal, BitVec.sub_self]
    rfl

private theorem zf_logic (f : Flags) (af : Bool) (a : Val) :
    (Flags.logic .q a af f).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl


private theorem below {a b : Val} {p : Prop} [Decidable p]
    (comparison : a.toNat < b.toNat ↔ p) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide p := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = _
  rw [Libp2p.ShellSize.X86_64.condition_below]
  simp only [comparison]

private theorem matchedFlag {a b : Val} (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (b = a) := by
  rw [equality_flag]
  by_cases same : a = b
  · subst b; rfl
  · simp [same, Ne.symm same]

private theorem phaseFlag (p : BitVec 32) (f : Flags) :
    Cc.eval .e (Flags.sub .d (p.setWidth 64) 0 f) = !decide (p ≠ 0) := by
  rw [cc_phase, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  change decide (p = 0#32) = !decide (p ≠ 0#32)
  by_cases h : p = 0#32 <;> simp [h]

private theorem quicFlag (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q (a &&& 1024#64) af f) =
      !decide (a.getLsbD quicBit = true) := by
  change (Flags.logic .q (a &&& 1024#64) af f).zf = _
  rw [zf_logic]
  by_cases z : a &&& 1024#64 = 0#64
  · have h : a.getLsbD quicBit = false :=
      Bool.eq_false_iff.mpr (fun q => (quic_mask a).mpr q z)
    simp [z, h]
  · have h := (quic_mask a).mp z
    simp [z, h]

private theorem sval_quad (v : Val) : Value.sval .q v = v.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp [Value.sval, Value.uval, Value.msb, Size.bits, Size.signBit, BitVec.msb, BitVec.getMsbD]

private theorem multiplied_value (s : Cpu) :
    (multiplied s).regs.rax = s.regs.rax * 1680#64 := by
  have low (a b : Val) : (Value.imulPair .q a b).1 = a * b := by
    simp only [Value.imulPair, sval_quad]
    have mask (p : Int) : BitVec.ofNat 64 ((p % 2^128).toNat % 2^64) = BitVec.ofInt 64 p := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    change BitVec.ofNat 64 (((a.toInt * b.toInt) % 2^128).toNat % 2^64) = _
    rw [mask, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  change (Value.imulPair .q s.regs.rax 1680).1 = _
  exact low _ _

private theorem trunc32 (v : BitVec 32) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  rw [ShellAddress.X86_64.dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem imageOut {base : Val} {s : Cpu} {q : Lookup} (entry : Entry base s q) :
    ImageLoaded base (referenceMemory s q) := by
  apply image_transport entry.loaded
  intro j bound
  apply writeN_outside
  intro i fit
  exact (entry.codeSeparate ⟨i, fit⟩ ⟨j, bound⟩).symm

private theorem stackOut {base : Val} {s : Cpu} {q : Lookup} (entry : Entry base s q) :
    (referenceMemory s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro i hi
  exact (entry.stackSeparate ⟨i, hi⟩ ⟨j, hj⟩).symm

/-- Execute the fetched linked leaf, with the full ordered memory and stack trace. -/
theorem executes (base : Val) (s : Cpu) (q : Lookup) (entry : Entry base s q) :
    ∃ final, Retires base (callTrace base s q) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s q ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .r8, .r9, .r10, .rsp] : List GPR) →
        final.regs.get r = s.regs.get r) := by
  let a0 := s
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have mapAddress : BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64 =
      stateAddr s q.mapOffset := by
    rw [BitVec.add_comm (BitVec.ofNat 64 q.map)]
    have sh := q.shiftedMapAddress s.regs.rdi
    rw [BitVec.shiftLeft_eq_mul_twoPow] at sh
    exact sh
  have phaseAddress : s.regs.rdi + BitVec.ofNat 64 q.offset + 4#64 =
      stateAddr s (q.offset + phaseField) := by
    simp [stateAddr, phaseField, BitVec.ofNat_add, BitVec.add_assoc]
  have flagsAddress : s.regs.rdi + BitVec.ofNat 64 q.offset + 8#64 =
      stateAddr s (q.offset + flagsField) := by
    simp [stateAddr, flagsField, BitVec.ofNat_add, BitVec.add_assoc]
  have boundAddress : s.regs.rdi + BitVec.ofNat 64 q.offset + 1664#64 =
      stateAddr s (q.offset + QConnBind.handleInSlot) := by
    simp [stateAddr, QConnBind.handleInSlot, BitVec.ofNat_add, BitVec.add_assoc]
  have keyTrunc : Value.trunc .d (BitVec.ofNat 64 q.key) = BitVec.ofNat 64 q.key := by
    rw [← q.keyWord, trunc32]

  let a1 := (a0.setReg .q .rsi q.handle).setRip (a0.rip + 3#64)
  have step0 : effect 0 a0 = a1 := by
    change (a0.setReg .q .rsi (s.mem.readSize .q (inputAddr s))).setRip (a0.rip + 3#64) = _
    rw [entry.handleWord]
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (b := q) (s := a0) (t := a1)
    (by exact entry.loaded) (by exact entry.running) pc0
    (fun eq => False.elim ((by decide : (0 : Fin 23).val ≠ 22) eq)) (by
      change (a0.rip, _) = (base + 0#64, _)
      rw [pc0]
      change (_, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
      simp only [BitVec.add_zero] <;> rfl) step0
  let a2 := (a1.setReg .q .r8 (BitVec.ofNat 64 q.key)).setRip (a1.rip + 3#64)
  have step1 : effect 1 a1 = a2 := by
    change (a1.setReg .d .r8 (Value.trunc .d q.handle)).setRip (a1.rip + 3#64) = _
    rw [ShellAddress.X86_64.dword, q.keyWord]
    simp [a2, Cpu.setReg, Value.writeView, keyTrunc]
  have pc2 : a2.rip = base + 6#64 := by
    change a1.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have o1 := observeAt 1 (initial := s) (b := q) (s := a1) (t := a2)
    (by exact entry.loaded) (by exact entry.running) pc1
    (fun eq => False.elim ((by decide : (1 : Fin 23).val ≠ 22) eq)) (by
      change (a1.rip, _) = (base + 3#64, _)
      rw [pc1]
      rfl) step1
  let a3 := (a2.setReg .q .r9 (BitVec.ofNat 64 q.geometry.count)).setRip (a2.rip + 7#64)
  have step2 : effect 2 a2 = a3 := by
    change (a2.setReg .q .r9 (s.mem.readSize .q (stateAddr s Conn.stateCountField))).setRip (a2.rip + 7#64) = _
    rw [entry.countWord]
  have pc3 : a3.rip = base + 13#64 := by
    change a2.rip + 7#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have o2 := observeAt 2 (initial := s) (b := q) (s := a2) (t := a3)
    (by exact entry.loaded) (by exact entry.running) pc2
    (fun eq => False.elim ((by decide : (2 : Fin 23).val ≠ 22) eq)) (by
      change (a2.rip, _) = (base + 6#64, _)
      rw [pc2]
      change (_, [(false, s.regs.rdi + 0#64 + 1304#64, 8)]) = _
      simp only [BitVec.add_zero] <;> rfl) step2
  let a4 := (a3.setFlags (Flags.sub .q (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count) a3.flags)).setRip (a3.rip + 3#64)
  have step3 : effect 3 a3 = a4 := rfl
  have pc4 : a4.rip = base + 16#64 := by
    change a3.rip + 3#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have o3 := observeAt 3 (initial := s) (b := q) (s := a3) (t := a4)
    (by exact entry.loaded) (by exact entry.running) pc3
    (fun eq => False.elim ((by decide : (3 : Fin 23).val ≠ 22) eq)) (by
      change (a3.rip, _) = (base + 13#64, _)
      rw [pc3]
      rfl) step3
  have test4 : Cc.eval .ae a4.flags = !decide q.inMap := by
    exact below q.compareKey a3.flags
  by_cases hMap : q.inMap
  · let a5 := a4.setRip (a4.rip + 2#64)
    have step4 : effect 4 a4 = a5 := by
      change (if Cc.eval .ae a4.flags then a4.setRipChecked (a4.rip + 2#64 + 63#64) else a4.setRip (a4.rip + 2#64)) = _
      rw [test4]
      simp only [hMap, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
    have pc5 : a5.rip = base + 18#64 := by
      change a4.rip + 2#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a5)
      (by exact entry.loaded) (by exact entry.running) pc4
      (fun eq => False.elim ((by decide : (4 : Fin 23).val ≠ 22) eq)) (by
        change (a4.rip, _) = (base + 16#64, _)
        rw [pc4]
        rfl) step4
    let a6 := (a5.setReg .q .rcx (BitVec.ofNat 64 q.map)).setRip (a5.rip + 7#64)
    have step5 : effect 5 a5 = a6 := by
      change (a5.setReg .q .rcx (s.mem.readSize .q (stateAddr s QConnBind.mapField))).setRip (a5.rip + 7#64) = _
      rw [entry.mapWord]
    have pc6 : a6.rip = base + 25#64 := by
      change a5.rip + 7#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (b := q) (s := a5) (t := a6)
      (by exact entry.loaded) (by exact entry.running) pc5
      (fun eq => False.elim ((by decide : (5 : Fin 23).val ≠ 22) eq)) (by
        change (a5.rip, _) = (base + 18#64, _)
        rw [pc5]
        change (_, [(false, s.regs.rdi + 0#64 + 1496#64, 8)]) = _
        simp only [BitVec.add_zero] <;> rfl) step5
    let a7 := ((a6.setFlags (Flags.add .q (BitVec.ofNat 64 q.map) s.regs.rdi a6.flags)).setReg .q .rcx (BitVec.ofNat 64 q.map + s.regs.rdi)).setRip (a6.rip + 3#64)
    have step6 : effect 6 a6 = a7 := rfl
    have pc7 : a7.rip = base + 28#64 := by
      change a6.rip + 3#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have o6 := observeAt 6 (initial := s) (b := q) (s := a6) (t := a7)
      (by exact entry.loaded) (by exact entry.running) pc6
      (fun eq => False.elim ((by decide : (6 : Fin 23).val ≠ 22) eq)) (by
        change (a6.rip, _) = (base + 25#64, _)
        rw [pc6]
        rfl) step6
    let a8 := (a7.setReg .q .rax ((q.entry q.key).setWidth 64)).setRip (a7.rip + 4#64)
    have step7 : effect 7 a7 = a8 := by
      change (a7.setReg .d .rax (s.mem.readSize .d
        (BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64))).setRip (a7.rip + 4#64) = _
      rw [mapAddress, entry.indexWord hMap]
      simp [a8, Cpu.setReg, Value.writeView, trunc32]
    have pc8 : a8.rip = base + 32#64 := by
      change a7.rip + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a8)
      (by exact entry.loaded) (by exact entry.running) pc7
      (fun eq => False.elim ((by decide : (7 : Fin 23).val ≠ 22) eq)) (by
        change (a7.rip, _) = (base + 28#64, _)
        rw [pc7]
        change (_, [(false, BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64 + 0#64, 4)]) = _
        simp only [BitVec.add_zero, mapAddress] <;> rfl) step7
    let a9 := (a8.setFlags (Flags.sub .q ((q.entry q.key).setWidth 64) (BitVec.ofNat 64 q.geometry.count) a8.flags)).setRip (a8.rip + 3#64)
    have step8 : effect 8 a8 = a9 := rfl
    have pc9 : a9.rip = base + 35#64 := by
      change a8.rip + 3#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have o8 := observeAt 8 (initial := s) (b := q) (s := a8) (t := a9)
      (by exact entry.loaded) (by exact entry.running) pc8
      (fun eq => False.elim ((by decide : (8 : Fin 23).val ≠ 22) eq)) (by
        change (a8.rip, _) = (base + 32#64, _)
        rw [pc8]
        rfl) step8
    have test9 : Cc.eval .ae a9.flags = !decide q.inRows := by
      exact below q.compareIndex a8.flags
    by_cases hRows : q.inRows
    · let a10 := a9.setRip (a9.rip + 2#64)
      have step9 : effect 9 a9 = a10 := by
        change (if Cc.eval .ae a9.flags then a9.setRipChecked (a9.rip + 2#64 + 44#64) else a9.setRip (a9.rip + 2#64)) = _
        rw [test9]
        simp only [hRows, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
      have pc10 : a10.rip = base + 37#64 := by
        change a9.rip + 2#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a10)
        (by exact entry.loaded) (by exact entry.running) pc9
        (fun eq => False.elim ((by decide : (9 : Fin 23).val ≠ 22) eq)) (by
          change (a9.rip, _) = (base + 35#64, _)
          rw [pc9]
          rfl) step9
      let a11 := multiplied a10
      have step10 : effect 10 a10 = a11 := rfl
      have pc11 : a11.rip = base + 44#64 := by
        change a10.rip + 7#64 = _
        rw [pc10, BitVec.add_assoc]
        rfl
      have o10 := observeAt 10 (initial := s) (b := q) (s := a10) (t := a11)
        (by exact entry.loaded) (by exact entry.running) pc10
        (fun eq => False.elim ((by decide : (10 : Fin 23).val ≠ 22) eq)) (by
          change (a10.rip, _) = (base + 37#64, _)
          rw [pc10]
          rfl) step10
      let a12 := ((a11.setFlags (Flags.add .q a11.regs.rax (BitVec.ofNat 64 q.geometry.start) a11.flags)).setReg .q .rax (BitVec.ofNat 64 q.offset)).setRip (a11.rip + 7#64)
      have step11 : effect 11 a11 = a12 := by
        change ((a11.setFlags (Flags.add .q a11.regs.rax (s.mem.readSize .q (stateAddr s Conn.stateStartField)) a11.flags)).setReg .q .rax
          (a11.regs.rax + s.mem.readSize .q (stateAddr s Conn.stateStartField))).setRip (a11.rip + 7#64) = _
        rw [entry.startWord]
        have offset : a11.regs.rax + BitVec.ofNat 64 q.geometry.start = BitVec.ofNat 64 q.offset := by
          rw [BitVec.add_comm, show a11.regs.rax = _ from multiplied_value a10]
          exact q.offsetWord
        rw [offset]
      have pc12 : a12.rip = base + 51#64 := by
        change a11.rip + 7#64 = _
        rw [pc11, BitVec.add_assoc]
        rfl
      have o11 := observeAt 11 (initial := s) (b := q) (s := a11) (t := a12)
        (by exact entry.loaded) (by exact entry.running) pc11
        (fun eq => False.elim ((by decide : (11 : Fin 23).val ≠ 22) eq)) (by
          change (a11.rip, _) = (base + 44#64, _)
          rw [pc11]
          change (_, [(false, s.regs.rdi + 0#64 + 1296#64, 8)]) = _
          simp only [BitVec.add_zero] <;> rfl) step11
      let a13 := (a12.setReg .q .r10 (s.regs.rdi + BitVec.ofNat 64 q.offset)).setRip (a12.rip + 4#64)
      have step12 : effect 12 a12 = a13 := rfl
      have pc13 : a13.rip = base + 55#64 := by
        change a12.rip + 4#64 = _
        rw [pc12, BitVec.add_assoc]
        rfl
      have o12 := observeAt 12 (initial := s) (b := q) (s := a12) (t := a13)
        (by exact entry.loaded) (by exact entry.running) pc12
        (fun eq => False.elim ((by decide : (12 : Fin 23).val ≠ 22) eq)) (by
          change (a12.rip, _) = (base + 51#64, _)
          rw [pc12]
          rfl) step12
      let a14 := (a13.setFlags (Flags.sub .d ((q.phase q.index).setWidth 64) 0 a13.flags)).setRip (a13.rip + 5#64)
      have step13 : effect 13 a13 = a14 := by
        change (a13.setFlags (Flags.sub .d (s.mem.readSize .d (s.regs.rdi + BitVec.ofNat 64 q.offset + 4#64))
          0 a13.flags)).setRip (a13.rip + 5#64) = _
        rw [phaseAddress, entry.phaseWord hMap hRows]
      have pc14 : a14.rip = base + 60#64 := by
        change a13.rip + 5#64 = _
        rw [pc13, BitVec.add_assoc]
        rfl
      have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a14)
        (by exact entry.loaded) (by exact entry.running) pc13
        (fun eq => False.elim ((by decide : (13 : Fin 23).val ≠ 22) eq)) (by
          change (a13.rip, _) = (base + 55#64, _)
          rw [pc13]
          change (_, [(false, s.regs.rdi + BitVec.ofNat 64 q.offset + 0#64 + 4#64, 4)]) = _
          simp only [BitVec.add_zero, phaseAddress] <;> rfl) step13
      have test14 : Cc.eval .e a14.flags = !decide q.active := by
        exact phaseFlag (q.phase q.index) a13.flags
      by_cases hActive : q.active
      · let a15 := a14.setRip (a14.rip + 2#64)
        have step14 : effect 14 a14 = a15 := by
          change (if Cc.eval .e a14.flags then a14.setRipChecked (a14.rip + 2#64 + 19#64) else a14.setRip (a14.rip + 2#64)) = _
          rw [test14]
          simp only [hActive, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
        have pc15 : a15.rip = base + 62#64 := by
          change a14.rip + 2#64 = _
          rw [pc14, BitVec.add_assoc]
          rfl
        have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a15)
          (by exact entry.loaded) (by exact entry.running) pc14
          (fun eq => False.elim ((by decide : (14 : Fin 23).val ≠ 22) eq)) (by
            change (a14.rip, _) = (base + 60#64, _)
            rw [pc14]
            rfl) step14
        let a16 := (a15.undefBit.2.setFlags (Flags.logic .q (q.flags q.index &&& 1024#64) a15.undefBit.1 a15.flags)).setRip (a15.rip + 8#64)
        have step15 : effect 15 a15 = a16 := by
          change (a15.undefBit.2.setFlags (Flags.logic .q
            (s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 q.offset + 8#64) &&& 1024#64)
            a15.undefBit.1 a15.flags)).setRip (a15.rip + 8#64) = _
          rw [flagsAddress, entry.flagsWord hMap hRows hActive]
        have pc16 : a16.rip = base + 70#64 := by
          change a15.rip + 8#64 = _
          rw [pc15, BitVec.add_assoc]
          rfl
        have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a16)
          (by exact entry.loaded) (by exact entry.running) pc15
          (fun eq => False.elim ((by decide : (15 : Fin 23).val ≠ 22) eq)) (by
            change (a15.rip, _) = (base + 62#64, _)
            rw [pc15]
            change (_, [(false, s.regs.rdi + BitVec.ofNat 64 q.offset + 0#64 + 8#64, 8)]) = _
            simp only [BitVec.add_zero, flagsAddress] <;> rfl) step15
        have test16 : Cc.eval .e a16.flags = !decide q.quic := by
          exact quicFlag a15.flags a15.undefBit.1 (q.flags q.index)
        by_cases hQuic : q.quic
        · let a17 := a16.setRip (a16.rip + 2#64)
          have step16 : effect 16 a16 = a17 := by
            change (if Cc.eval .e a16.flags then a16.setRipChecked (a16.rip + 2#64 + 9#64) else a16.setRip (a16.rip + 2#64)) = _
            rw [test16]
            simp only [hQuic, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
          have pc17 : a17.rip = base + 72#64 := by
            change a16.rip + 2#64 = _
            rw [pc16, BitVec.add_assoc]
            rfl
          have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
            (by exact entry.loaded) (by exact entry.running) pc16
            (fun eq => False.elim ((by decide : (16 : Fin 23).val ≠ 22) eq)) (by
              change (a16.rip, _) = (base + 70#64, _)
              rw [pc16]
              rfl) step16
          let a18 := (a17.setFlags (Flags.sub .q q.handle (q.boundHandle q.index) a17.flags)).setRip (a17.rip + 7#64)
          have step17 : effect 17 a17 = a18 := by
            change (a17.setFlags (Flags.sub .q q.handle
              (s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 q.offset + 1664#64)) a17.flags)).setRip (a17.rip + 7#64) = _
            rw [boundAddress, entry.boundWord hMap hRows hActive hQuic]
          have pc18 : a18.rip = base + 79#64 := by
            change a17.rip + 7#64 = _
            rw [pc17, BitVec.add_assoc]
            rfl
          have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
            (by exact entry.loaded) (by exact entry.running) pc17
            (fun eq => False.elim ((by decide : (17 : Fin 23).val ≠ 22) eq)) (by
              change (a17.rip, _) = (base + 72#64, _)
              rw [pc17]
              change (_, [(false, s.regs.rdi + BitVec.ofNat 64 q.offset + 0#64 + 1664#64, 8)]) = _
              simp only [BitVec.add_zero, boundAddress] <;> rfl) step17
          have test18 : Cc.eval .e a18.flags = decide q.matches := by
            exact matchedFlag a17.flags
          by_cases hMatches : q.matches
          · let a20 := a18.setRip (a18.rip + 4#64)
            have step18 : effect 18 a18 = a20 := by
              change (if Cc.eval .e a18.flags then a18.setRipChecked (a18.rip + 2#64 + 2#64) else a18.setRip (a18.rip + 2#64)) = _
              rw [test18]
              have dest : a18.rip + 2#64 + 2#64 = base + 83#64 := by
                rw [pc18, BitVec.add_assoc, BitVec.add_assoc]
                rfl
              rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.matchedCanonical]
              have advance : a18.rip + 4#64 = base + 83#64 := by
                rw [pc18, BitVec.add_assoc]
                rfl
              change (if decide q.matches then a18.setRip (base + 83#64)
                else a18.setRip (a18.rip + 2#64)) =
                  a18.setRip (a18.rip + 4#64)
              rw [advance]
              simp only [hMatches, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
            have pc20 : a20.rip = base + 83#64 := by
              change a18.rip + 4#64 = _
              rw [pc18, BitVec.add_assoc]
              rfl
            have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a20)
              (by exact entry.loaded) (by exact entry.running) pc18
              (fun eq => False.elim ((by decide : (18 : Fin 23).val ≠ 22) eq)) (by
                change (a18.rip, _) = (base + 79#64, _)
                rw [pc18]
                rfl) step18
            have resultWord : BitVec.ofNat 64 q.result = BitVec.ofNat 64 q.offset := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
            have step20 : effect 20 a20 = a21 := by
              change ({a20 with mem := s.mem.writeSize .q (resultAddr s) (BitVec.ofNat 64 q.offset)} : Cpu).setRip (a20.rip + 3#64) = _
              rw [← resultWord]
              rfl
            have pc21 : a21.rip = base + 86#64 := by
              change a20.rip + 3#64 = _
              rw [pc20, BitVec.add_assoc]
              rfl
            have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
              (by exact entry.loaded) (by exact entry.running) pc20
              (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
                change (a20.rip, _) = (base + 83#64, _)
                rw [pc20]
                change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
                simp only [BitVec.add_zero] <;> rfl) step20
            let a22 := cleared a21
            have step21 : effect 21 a21 = a22 := rfl
            have pc22 : a22.rip = base + 88#64 := by
              change a21.rip + 2#64 = _
              rw [pc21, BitVec.add_assoc]
              rfl
            have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
              (by exact imageOut entry) (by exact entry.running) pc21
              (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
                change (a21.rip, _) = (base + 86#64, _)
                rw [pc21]
                rfl) step21
            let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
            have step22 : effect 22 a22 = a23 := by
              change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
              rw [stackOut entry]

            have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
              (by exact imageOut entry) (by exact entry.running) pc22
              (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
                change (a22.rip, _) = (base + 88#64, _)
                rw [pc22]
                rfl) step22
            refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
            · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22] := by
                simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches] <;> rfl
              simp only [callTrace, route, List.map_cons, List.map_nil]
              exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o20 (.next o21 (.next o22 (.done a23))))))))))))))))))))))
            · intro r preserve
              cases r <;> first | rfl | (exfalso; apply preserve; simp)
          · let a19 := a18.setRip (a18.rip + 2#64)
            have step18 : effect 18 a18 = a19 := by
              change (if Cc.eval .e a18.flags then a18.setRipChecked (a18.rip + 2#64 + 2#64) else a18.setRip (a18.rip + 2#64)) = _
              rw [test18]
              simp only [hMatches, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
            have pc19 : a19.rip = base + 81#64 := by
              change a18.rip + 2#64 = _
              rw [pc18, BitVec.add_assoc]
              rfl
            have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
              (by exact entry.loaded) (by exact entry.running) pc18
              (fun eq => False.elim ((by decide : (18 : Fin 23).val ≠ 22) eq)) (by
                change (a18.rip, _) = (base + 79#64, _)
                rw [pc18]
                rfl) step18
            let a20 := cleared a19
            have step19 : effect 19 a19 = a20 := rfl
            have pc20 : a20.rip = base + 83#64 := by
              change a19.rip + 2#64 = _
              rw [pc19, BitVec.add_assoc]
              rfl
            have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
              (by exact entry.loaded) (by exact entry.running) pc19
              (fun eq => False.elim ((by decide : (19 : Fin 23).val ≠ 22) eq)) (by
                change (a19.rip, _) = (base + 81#64, _)
                rw [pc19]
                rfl) step19
            have resultWord : BitVec.ofNat 64 q.result = 0 := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
            have step20 : effect 20 a20 = a21 := by
              change ({a20 with mem := s.mem.writeSize .q (resultAddr s) 0} : Cpu).setRip (a20.rip + 3#64) = _
              rw [← resultWord]
              rfl
            have pc21 : a21.rip = base + 86#64 := by
              change a20.rip + 3#64 = _
              rw [pc20, BitVec.add_assoc]
              rfl
            have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
              (by exact entry.loaded) (by exact entry.running) pc20
              (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
                change (a20.rip, _) = (base + 83#64, _)
                rw [pc20]
                change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
                simp only [BitVec.add_zero] <;> rfl) step20
            let a22 := cleared a21
            have step21 : effect 21 a21 = a22 := rfl
            have pc22 : a22.rip = base + 88#64 := by
              change a21.rip + 2#64 = _
              rw [pc21, BitVec.add_assoc]
              rfl
            have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
              (by exact imageOut entry) (by exact entry.running) pc21
              (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
                change (a21.rip, _) = (base + 86#64, _)
                rw [pc21]
                rfl) step21
            let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
            have step22 : effect 22 a22 = a23 := by
              change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
              rw [stackOut entry]

            have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
              (by exact imageOut entry) (by exact entry.running) pc22
              (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
                change (a22.rip, _) = (base + 88#64, _)
                rw [pc22]
                rfl) step22
            refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
            · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by
                simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches] <;> rfl
              simp only [callTrace, route, List.map_cons, List.map_nil]
              exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o19 (.next o20 (.next o21 (.next o22 (.done a23)))))))))))))))))))))))
            · intro r preserve
              cases r <;> first | rfl | (exfalso; apply preserve; simp)
        · let a19 := a16.setRip (a16.rip + 11#64)
          have step16 : effect 16 a16 = a19 := by
            change (if Cc.eval .e a16.flags then a16.setRipChecked (a16.rip + 2#64 + 9#64) else a16.setRip (a16.rip + 2#64)) = _
            rw [test16]
            have dest : a16.rip + 2#64 + 9#64 = base + 81#64 := by
              rw [pc16, BitVec.add_assoc, BitVec.add_assoc]
              rfl
            rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missedCanonical]
            have advance : a16.rip + 11#64 = base + 81#64 := by
              rw [pc16, BitVec.add_assoc]
              rfl
            change (if !decide q.quic then a16.setRip (base + 81#64)
              else a16.setRip (a16.rip + 2#64)) =
                a16.setRip (a16.rip + 11#64)
            rw [advance]
            simp only [hQuic, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
          have pc19 : a19.rip = base + 81#64 := by
            change a16.rip + 11#64 = _
            rw [pc16, BitVec.add_assoc]
            rfl
          have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a19)
            (by exact entry.loaded) (by exact entry.running) pc16
            (fun eq => False.elim ((by decide : (16 : Fin 23).val ≠ 22) eq)) (by
              change (a16.rip, _) = (base + 70#64, _)
              rw [pc16]
              rfl) step16
          let a20 := cleared a19
          have step19 : effect 19 a19 = a20 := rfl
          have pc20 : a20.rip = base + 83#64 := by
            change a19.rip + 2#64 = _
            rw [pc19, BitVec.add_assoc]
            rfl
          have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
            (by exact entry.loaded) (by exact entry.running) pc19
            (fun eq => False.elim ((by decide : (19 : Fin 23).val ≠ 22) eq)) (by
              change (a19.rip, _) = (base + 81#64, _)
              rw [pc19]
              rfl) step19
          have resultWord : BitVec.ofNat 64 q.result = 0 := by
            simp [Lookup.result, hMap, hRows, hActive, hQuic]
          let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
          have step20 : effect 20 a20 = a21 := by
            change ({a20 with mem := s.mem.writeSize .q (resultAddr s) 0} : Cpu).setRip (a20.rip + 3#64) = _
            rw [← resultWord]
            rfl
          have pc21 : a21.rip = base + 86#64 := by
            change a20.rip + 3#64 = _
            rw [pc20, BitVec.add_assoc]
            rfl
          have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
            (by exact entry.loaded) (by exact entry.running) pc20
            (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
              change (a20.rip, _) = (base + 83#64, _)
              rw [pc20]
              change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
              simp only [BitVec.add_zero] <;> rfl) step20
          let a22 := cleared a21
          have step21 : effect 21 a21 = a22 := rfl
          have pc22 : a22.rip = base + 88#64 := by
            change a21.rip + 2#64 = _
            rw [pc21, BitVec.add_assoc]
            rfl
          have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
            (by exact imageOut entry) (by exact entry.running) pc21
            (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
              change (a21.rip, _) = (base + 86#64, _)
              rw [pc21]
              rfl) step21
          let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
          have step22 : effect 22 a22 = a23 := by
            change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
            rw [stackOut entry]

          have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
            (by exact imageOut entry) (by exact entry.running) pc22
            (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
              change (a22.rip, _) = (base + 88#64, _)
              rw [pc22]
              rfl) step22
          refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
          · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22] := by
              simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive, hQuic] <;> rfl
            simp only [callTrace, route, List.map_cons, List.map_nil]
            exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o19 (.next o20 (.next o21 (.next o22 (.done a23)))))))))))))))))))))
          · intro r preserve
            cases r <;> first | rfl | (exfalso; apply preserve; simp)
      · let a19 := a14.setRip (a14.rip + 21#64)
        have step14 : effect 14 a14 = a19 := by
          change (if Cc.eval .e a14.flags then a14.setRipChecked (a14.rip + 2#64 + 19#64) else a14.setRip (a14.rip + 2#64)) = _
          rw [test14]
          have dest : a14.rip + 2#64 + 19#64 = base + 81#64 := by
            rw [pc14, BitVec.add_assoc, BitVec.add_assoc]
            rfl
          rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missedCanonical]
          have advance : a14.rip + 21#64 = base + 81#64 := by
            rw [pc14, BitVec.add_assoc]
            rfl
          change (if !decide q.active then a14.setRip (base + 81#64)
            else a14.setRip (a14.rip + 2#64)) =
              a14.setRip (a14.rip + 21#64)
          rw [advance]
          simp only [hActive, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
        have pc19 : a19.rip = base + 81#64 := by
          change a14.rip + 21#64 = _
          rw [pc14, BitVec.add_assoc]
          rfl
        have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a19)
          (by exact entry.loaded) (by exact entry.running) pc14
          (fun eq => False.elim ((by decide : (14 : Fin 23).val ≠ 22) eq)) (by
            change (a14.rip, _) = (base + 60#64, _)
            rw [pc14]
            rfl) step14
        let a20 := cleared a19
        have step19 : effect 19 a19 = a20 := rfl
        have pc20 : a20.rip = base + 83#64 := by
          change a19.rip + 2#64 = _
          rw [pc19, BitVec.add_assoc]
          rfl
        have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
          (by exact entry.loaded) (by exact entry.running) pc19
          (fun eq => False.elim ((by decide : (19 : Fin 23).val ≠ 22) eq)) (by
            change (a19.rip, _) = (base + 81#64, _)
            rw [pc19]
            rfl) step19
        have resultWord : BitVec.ofNat 64 q.result = 0 := by
          simp [Lookup.result, hMap, hRows, hActive]
        let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
        have step20 : effect 20 a20 = a21 := by
          change ({a20 with mem := s.mem.writeSize .q (resultAddr s) 0} : Cpu).setRip (a20.rip + 3#64) = _
          rw [← resultWord]
          rfl
        have pc21 : a21.rip = base + 86#64 := by
          change a20.rip + 3#64 = _
          rw [pc20, BitVec.add_assoc]
          rfl
        have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
          (by exact entry.loaded) (by exact entry.running) pc20
          (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
            change (a20.rip, _) = (base + 83#64, _)
            rw [pc20]
            change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
            simp only [BitVec.add_zero] <;> rfl) step20
        let a22 := cleared a21
        have step21 : effect 21 a21 = a22 := rfl
        have pc22 : a22.rip = base + 88#64 := by
          change a21.rip + 2#64 = _
          rw [pc21, BitVec.add_assoc]
          rfl
        have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
          (by exact imageOut entry) (by exact entry.running) pc21
          (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
            change (a21.rip, _) = (base + 86#64, _)
            rw [pc21]
            rfl) step21
        let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
        have step22 : effect 22 a22 = a23 := by
          change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
          rw [stackOut entry]

        have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
          (by exact imageOut entry) (by exact entry.running) pc22
          (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
            change (a22.rip, _) = (base + 88#64, _)
            rw [pc22]
            rfl) step22
        refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
        · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22] := by
            simp [path, Lookup.path, Lookup.stage, hMap, hRows, hActive] <;> rfl
          simp only [callTrace, route, List.map_cons, List.map_nil]
          exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o19 (.next o20 (.next o21 (.next o22 (.done a23)))))))))))))))))))
        · intro r preserve
          cases r <;> first | rfl | (exfalso; apply preserve; simp)
    · let a19 := a9.setRip (a9.rip + 46#64)
      have step9 : effect 9 a9 = a19 := by
        change (if Cc.eval .ae a9.flags then a9.setRipChecked (a9.rip + 2#64 + 44#64) else a9.setRip (a9.rip + 2#64)) = _
        rw [test9]
        have dest : a9.rip + 2#64 + 44#64 = base + 81#64 := by
          rw [pc9, BitVec.add_assoc, BitVec.add_assoc]
          rfl
        rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missedCanonical]
        have advance : a9.rip + 46#64 = base + 81#64 := by
          rw [pc9, BitVec.add_assoc]
          rfl
        change (if !decide q.inRows then a9.setRip (base + 81#64)
          else a9.setRip (a9.rip + 2#64)) =
            a9.setRip (a9.rip + 46#64)
        rw [advance]
        simp only [hRows, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
      have pc19 : a19.rip = base + 81#64 := by
        change a9.rip + 46#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a19)
        (by exact entry.loaded) (by exact entry.running) pc9
        (fun eq => False.elim ((by decide : (9 : Fin 23).val ≠ 22) eq)) (by
          change (a9.rip, _) = (base + 35#64, _)
          rw [pc9]
          rfl) step9
      let a20 := cleared a19
      have step19 : effect 19 a19 = a20 := rfl
      have pc20 : a20.rip = base + 83#64 := by
        change a19.rip + 2#64 = _
        rw [pc19, BitVec.add_assoc]
        rfl
      have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
        (by exact entry.loaded) (by exact entry.running) pc19
        (fun eq => False.elim ((by decide : (19 : Fin 23).val ≠ 22) eq)) (by
          change (a19.rip, _) = (base + 81#64, _)
          rw [pc19]
          rfl) step19
      have resultWord : BitVec.ofNat 64 q.result = 0 := by
        simp [Lookup.result, hMap, hRows]
      let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
      have step20 : effect 20 a20 = a21 := by
        change ({a20 with mem := s.mem.writeSize .q (resultAddr s) 0} : Cpu).setRip (a20.rip + 3#64) = _
        rw [← resultWord]
        rfl
      have pc21 : a21.rip = base + 86#64 := by
        change a20.rip + 3#64 = _
        rw [pc20, BitVec.add_assoc]
        rfl
      have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
        (by exact entry.loaded) (by exact entry.running) pc20
        (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
          change (a20.rip, _) = (base + 83#64, _)
          rw [pc20]
          change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
          simp only [BitVec.add_zero] <;> rfl) step20
      let a22 := cleared a21
      have step21 : effect 21 a21 = a22 := rfl
      have pc22 : a22.rip = base + 88#64 := by
        change a21.rip + 2#64 = _
        rw [pc21, BitVec.add_assoc]
        rfl
      have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
        (by exact imageOut entry) (by exact entry.running) pc21
        (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
          change (a21.rip, _) = (base + 86#64, _)
          rw [pc21]
          rfl) step21
      let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
      have step22 : effect 22 a22 = a23 := by
        change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
        rw [stackOut entry]

      have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
        (by exact imageOut entry) (by exact entry.running) pc22
        (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
          change (a22.rip, _) = (base + 88#64, _)
          rw [pc22]
          rfl) step22
      refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
      · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21, 22] := by
          simp [path, Lookup.path, Lookup.stage, hMap, hRows] <;> rfl
        simp only [callTrace, route, List.map_cons, List.map_nil]
        exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o19 (.next o20 (.next o21 (.next o22 (.done a23))))))))))))))
      · intro r preserve
        cases r <;> first | rfl | (exfalso; apply preserve; simp)
  · let a19 := a4.setRip (a4.rip + 65#64)
    have step4 : effect 4 a4 = a19 := by
      change (if Cc.eval .ae a4.flags then a4.setRipChecked (a4.rip + 2#64 + 63#64) else a4.setRip (a4.rip + 2#64)) = _
      rw [test4]
      have dest : a4.rip + 2#64 + 63#64 = base + 81#64 := by
        rw [pc4, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missedCanonical]
      have advance : a4.rip + 65#64 = base + 81#64 := by
        rw [pc4, BitVec.add_assoc]
        rfl
      change (if !decide q.inMap then a4.setRip (base + 81#64)
        else a4.setRip (a4.rip + 2#64)) =
          a4.setRip (a4.rip + 65#64)
      rw [advance]
      simp only [hMap, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
    have pc19 : a19.rip = base + 81#64 := by
      change a4.rip + 65#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a19)
      (by exact entry.loaded) (by exact entry.running) pc4
      (fun eq => False.elim ((by decide : (4 : Fin 23).val ≠ 22) eq)) (by
        change (a4.rip, _) = (base + 16#64, _)
        rw [pc4]
        rfl) step4
    let a20 := cleared a19
    have step19 : effect 19 a19 = a20 := rfl
    have pc20 : a20.rip = base + 83#64 := by
      change a19.rip + 2#64 = _
      rw [pc19, BitVec.add_assoc]
      rfl
    have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
      (by exact entry.loaded) (by exact entry.running) pc19
      (fun eq => False.elim ((by decide : (19 : Fin 23).val ≠ 22) eq)) (by
        change (a19.rip, _) = (base + 81#64, _)
        rw [pc19]
        rfl) step19
    have resultWord : BitVec.ofNat 64 q.result = 0 := by
      simp [Lookup.result, hMap]
    let a21 := ({a20 with mem := referenceMemory s q} : Cpu).setRip (a20.rip + 3#64)
    have step20 : effect 20 a20 = a21 := by
      change ({a20 with mem := s.mem.writeSize .q (resultAddr s) 0} : Cpu).setRip (a20.rip + 3#64) = _
      rw [← resultWord]
      rfl
    have pc21 : a21.rip = base + 86#64 := by
      change a20.rip + 3#64 = _
      rw [pc20, BitVec.add_assoc]
      rfl
    have o20 := observeAt 20 (initial := s) (b := q) (s := a20) (t := a21)
      (by exact entry.loaded) (by exact entry.running) pc20
      (fun eq => False.elim ((by decide : (20 : Fin 23).val ≠ 22) eq)) (by
        change (a20.rip, _) = (base + 83#64, _)
        rw [pc20]
        change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
        simp only [BitVec.add_zero] <;> rfl) step20
    let a22 := cleared a21
    have step21 : effect 21 a21 = a22 := rfl
    have pc22 : a22.rip = base + 88#64 := by
      change a21.rip + 2#64 = _
      rw [pc21, BitVec.add_assoc]
      rfl
    have o21 := observeAt 21 (initial := s) (b := q) (s := a21) (t := a22)
      (by exact imageOut entry) (by exact entry.running) pc21
      (fun eq => False.elim ((by decide : (21 : Fin 23).val ≠ 22) eq)) (by
        change (a21.rip, _) = (base + 86#64, _)
        rw [pc21]
        rfl) step21
    let a23 := (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have step22 : effect 22 a22 = a23 := by
      change (a22.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
      rw [stackOut entry]

    have o22 := observeAt 22 (initial := s) (b := q) (s := a22) (t := a23)
      (by exact imageOut entry) (by exact entry.running) pc22
      (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
        change (a22.rip, _) = (base + 88#64, _)
        rw [pc22]
        rfl) step22
    refine ⟨a23, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
    · have route : path q = [0, 1, 2, 3, 4, 19, 20, 21, 22] := by
        simp [path, Lookup.path, Lookup.stage, hMap] <;> rfl
      simp only [callTrace, route, List.map_cons, List.map_nil]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o19 (.next o20 (.next o21 (.next o22 (.done a23)))))))))
    · intro r preserve
      cases r <;> first | rfl | (exfalso; apply preserve; simp)

end Libp2p.QConnOf.X86_64
