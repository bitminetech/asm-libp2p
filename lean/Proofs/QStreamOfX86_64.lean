import Proofs.ShellAddressX86_64Steps
import Proofs.QStreamOfX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QStreamOf.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 5800000

private theorem observeAt {base : Val} {initial s t : Cpu} {b : Lookup} (i : Fin 20)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (validReturn : i.val = 19 → canonical (s.mem.readSize .q s.regs.rsp) = true)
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

private theorem sval_quad (v : Val) : Value.sval .q v = v.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp [Value.sval, Value.uval, Value.msb, Size.bits, Size.signBit, BitVec.msb, BitVec.getMsbD]

private theorem multiplied_value (s : Cpu) :
    (multiplied s).regs.rax = s.regs.rax * 368#64 := by
  have low (a b : Val) : (Value.imulPair .q a b).1 = a * b := by
    simp only [Value.imulPair, sval_quad]
    have mask (p : Int) : BitVec.ofNat 64 ((p % 2^128).toNat % 2^64) = BitVec.ofInt 64 p := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    change BitVec.ofNat 64 (((a.toInt * b.toInt) % 2^128).toNat % 2^64) = _
    rw [mask, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  change (Value.imulPair .q s.regs.rax 368).1 = _
  exact low _ _

private theorem trunc32 (v : BitVec 32) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  rw [ShellAddress.X86_64.dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem imageOut {base : Val} {s : Cpu} {q : Lookup} (entry : Entry base s q) :
    ImageLoaded base (referenceMemory s q) := by
  apply image_transport entry.loaded
  intro j bound
  apply writeN_outside
  intro i fit
  exact (entry.outputCode ⟨i, fit⟩ ⟨j, bound⟩).symm

private theorem stackOut {base : Val} {s : Cpu} {q : Lookup} (entry : Entry base s q) :
    (referenceMemory s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro i hi
  exact (entry.outputStack ⟨i, hi⟩ ⟨j, hj⟩).symm

/-- Execute the fetched linked leaf, with the full ordered memory and stack trace. -/
theorem executes (base : Val) (s : Cpu) (q : Lookup) (entry : Entry base s q) :
    ∃ final, Retires base (callTrace base s q) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s q ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .r8, .r9, .rsp] : List GPR) →
        final.regs.get r = s.regs.get r) := by
  let a0 := s
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have mapAddress : BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64 =
      stateAddr s q.mapWord := by
    rw [BitVec.add_comm (BitVec.ofNat 64 q.map)]
    have sh := q.mapAddress s.regs.rdi
    rw [BitVec.shiftLeft_eq_mul_twoPow] at sh
    exact sh
  have phaseAddress : s.regs.rdi + BitVec.ofNat 64 q.slot + 4#64 =
      stateAddr s (q.slot + liveField) := by
    simp [stateAddr, liveField, BitVec.ofNat_add, BitVec.add_assoc]
  have boundAddress : s.regs.rdi + BitVec.ofNat 64 q.slot + 16#64 =
      stateAddr s (q.slot + idField) := by
    simp [stateAddr, idField, BitVec.ofNat_add, BitVec.add_assoc]
  have keyTrunc : Value.trunc .d (BitVec.ofNat 64 q.key) = BitVec.ofNat 64 q.key := by
    rw [← q.keyWord, trunc32]

  let a1 := (a0.setReg .q .r8 q.handle).setRip (a0.rip + 3#64)
  have step0 : effect 0 a0 = a1 := by
    change (a0.setReg .q .r8 (s.mem.readSize .q (inputAddr s))).setRip (a0.rip + 3#64) = _
    rw [entry.handleWord]
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (b := q) (s := a0) (t := a1)
    (by exact entry.loaded) (by exact entry.running) pc0
    (fun eq => False.elim ((by decide : (0 : Fin 20).val ≠ 19) eq)) (by
      change (a0.rip, _) = (base + 0#64, _)
      rw [pc0]
      change (_, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
      simp only [BitVec.add_zero] <;> rfl) step0
  let a2 := (a1.setReg .q .rcx (BitVec.ofNat 64 q.key)).setRip (a1.rip + 3#64)
  have step1 : effect 1 a1 = a2 := by
    change (a1.setReg .d .rcx (Value.trunc .d q.handle)).setRip (a1.rip + 3#64) = _
    rw [ShellAddress.X86_64.dword, q.keyWord]
    simp [a2, Cpu.setReg, Value.writeView, keyTrunc]
  have pc2 : a2.rip = base + 6#64 := by
    change a1.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have o1 := observeAt 1 (initial := s) (b := q) (s := a1) (t := a2)
    (by exact entry.loaded) (by exact entry.running) pc1
    (fun eq => False.elim ((by decide : (1 : Fin 20).val ≠ 19) eq)) (by
      change (a1.rip, _) = (base + 3#64, _)
      rw [pc1]
      rfl) step1
  let a3 := (a2.setReg .q .r9 (BitVec.ofNat 64 q.geometry.count)).setRip (a2.rip + 7#64)
  have step2 : effect 2 a2 = a3 := by
    change (a2.setReg .q .r9 (s.mem.readSize .q (stateAddr s QStreamBind.stateCountField))).setRip (a2.rip + 7#64) = _
    rw [entry.countWord]
  have pc3 : a3.rip = base + 13#64 := by
    change a2.rip + 7#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have o2 := observeAt 2 (initial := s) (b := q) (s := a2) (t := a3)
    (by exact entry.loaded) (by exact entry.running) pc2
    (fun eq => False.elim ((by decide : (2 : Fin 20).val ≠ 19) eq)) (by
      change (a2.rip, _) = (base + 6#64, _)
      rw [pc2]
      change (_, [(false, s.regs.rdi + 0#64 + 1320#64, 8)]) = _
      simp only [BitVec.add_zero] <;> rfl) step2
  let a4 := (a3.setFlags (Flags.sub .q (BitVec.ofNat 64 q.key) (BitVec.ofNat 64 q.geometry.count) a3.flags)).setRip (a3.rip + 3#64)
  have step3 : effect 3 a3 = a4 := rfl
  have pc4 : a4.rip = base + 16#64 := by
    change a3.rip + 3#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have o3 := observeAt 3 (initial := s) (b := q) (s := a3) (t := a4)
    (by exact entry.loaded) (by exact entry.running) pc3
    (fun eq => False.elim ((by decide : (3 : Fin 20).val ≠ 19) eq)) (by
      change (a3.rip, _) = (base + 13#64, _)
      rw [pc3]
      rfl) step3
  have test4 : Cc.eval .ae a4.flags = !decide (q.key < q.geometry.count) := by
    exact below q.keyBound a3.flags
  by_cases hMap : (q.key < q.geometry.count)
  · let a5 := a4.setRip (a4.rip + 2#64)
    have step4 : effect 4 a4 = a5 := by
      change (if Cc.eval .ae a4.flags then a4.setRipChecked (a4.rip + 2#64 + 46#64) else a4.setRip (a4.rip + 2#64)) = _
      rw [test4]
      simp only [hMap, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
    have pc5 : a5.rip = base + 18#64 := by
      change a4.rip + 2#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a5)
      (by exact entry.loaded) (by exact entry.running) pc4
      (fun eq => False.elim ((by decide : (4 : Fin 20).val ≠ 19) eq)) (by
        change (a4.rip, _) = (base + 16#64, _)
        rw [pc4]
        rfl) step4
    let a6 := (a5.setReg .q .rsi (BitVec.ofNat 64 q.map)).setRip (a5.rip + 7#64)
    have step5 : effect 5 a5 = a6 := by
      change (a5.setReg .q .rsi (s.mem.readSize .q (stateAddr s QStreamBind.mapField))).setRip (a5.rip + 7#64) = _
      rw [entry.mapWord]
    have pc6 : a6.rip = base + 25#64 := by
      change a5.rip + 7#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (b := q) (s := a5) (t := a6)
      (by exact entry.loaded) (by exact entry.running) pc5
      (fun eq => False.elim ((by decide : (5 : Fin 20).val ≠ 19) eq)) (by
        change (a5.rip, _) = (base + 18#64, _)
        rw [pc5]
        change (_, [(false, s.regs.rdi + 0#64 + 1488#64, 8)]) = _
        simp only [BitVec.add_zero] <;> rfl) step5
    let a7 := ((a6.setFlags (Flags.add .q (BitVec.ofNat 64 q.map) s.regs.rdi a6.flags)).setReg .q .rsi (BitVec.ofNat 64 q.map + s.regs.rdi)).setRip (a6.rip + 3#64)
    have step6 : effect 6 a6 = a7 := rfl
    have pc7 : a7.rip = base + 28#64 := by
      change a6.rip + 3#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have o6 := observeAt 6 (initial := s) (b := q) (s := a6) (t := a7)
      (by exact entry.loaded) (by exact entry.running) pc6
      (fun eq => False.elim ((by decide : (6 : Fin 20).val ≠ 19) eq)) (by
        change (a6.rip, _) = (base + 25#64, _)
        rw [pc6]
        rfl) step6
    let a8 := (a7.setReg .q .rax (q.index.setWidth 64)).setRip (a7.rip + 3#64)
    have step7 : effect 7 a7 = a8 := by
      change (a7.setReg .d .rax (s.mem.readSize .d
        (BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64))).setRip (a7.rip + 3#64) = _
      rw [mapAddress, entry.indexWord hMap]
      simp [a8, Cpu.setReg, Value.writeView, trunc32]
    have pc8 : a8.rip = base + 31#64 := by
      change a7.rip + 3#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a8)
      (by exact entry.loaded) (by exact entry.running) pc7
      (fun eq => False.elim ((by decide : (7 : Fin 20).val ≠ 19) eq)) (by
        change (a7.rip, _) = (base + 28#64, _)
        rw [pc7]
        change (_, [(false, BitVec.ofNat 64 q.map + s.regs.rdi + BitVec.ofNat 64 q.key * 4#64 + 0#64, 4)]) = _
        simp only [BitVec.add_zero, mapAddress] <;> rfl) step7
    let a9 := (a8.setFlags (Flags.sub .q (q.index.setWidth 64) (BitVec.ofNat 64 q.geometry.count) a8.flags)).setRip (a8.rip + 3#64)
    have step8 : effect 8 a8 = a9 := rfl
    have pc9 : a9.rip = base + 34#64 := by
      change a8.rip + 3#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have o8 := observeAt 8 (initial := s) (b := q) (s := a8) (t := a9)
      (by exact entry.loaded) (by exact entry.running) pc8
      (fun eq => False.elim ((by decide : (8 : Fin 20).val ≠ 19) eq)) (by
        change (a8.rip, _) = (base + 31#64, _)
        rw [pc8]
        rfl) step8
    have test9 : Cc.eval .ae a9.flags = !decide (q.index.toNat < q.geometry.count) := by
      exact below q.indexBound a8.flags
    by_cases hRows : (q.index.toNat < q.geometry.count)
    · let a10 := a9.setRip (a9.rip + 2#64)
      have step9 : effect 9 a9 = a10 := by
        change (if Cc.eval .ae a9.flags then a9.setRipChecked (a9.rip + 2#64 + 28#64) else a9.setRip (a9.rip + 2#64)) = _
        rw [test9]
        simp only [hRows, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
      have pc10 : a10.rip = base + 36#64 := by
        change a9.rip + 2#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a10)
        (by exact entry.loaded) (by exact entry.running) pc9
        (fun eq => False.elim ((by decide : (9 : Fin 20).val ≠ 19) eq)) (by
          change (a9.rip, _) = (base + 34#64, _)
          rw [pc9]
          rfl) step9
      let a11 := multiplied a10
      have step10 : effect 10 a10 = a11 := rfl
      have pc11 : a11.rip = base + 43#64 := by
        change a10.rip + 7#64 = _
        rw [pc10, BitVec.add_assoc]
        rfl
      have o10 := observeAt 10 (initial := s) (b := q) (s := a10) (t := a11)
        (by exact entry.loaded) (by exact entry.running) pc10
        (fun eq => False.elim ((by decide : (10 : Fin 20).val ≠ 19) eq)) (by
          change (a10.rip, _) = (base + 36#64, _)
          rw [pc10]
          rfl) step10
      let a12 := ((a11.setFlags (Flags.add .q a11.regs.rax (BitVec.ofNat 64 q.geometry.start) a11.flags)).setReg .q .rax (BitVec.ofNat 64 q.slot)).setRip (a11.rip + 7#64)
      have step11 : effect 11 a11 = a12 := by
        change ((a11.setFlags (Flags.add .q a11.regs.rax (s.mem.readSize .q (stateAddr s QStreamBind.stateStartField)) a11.flags)).setReg .q .rax
          (a11.regs.rax + s.mem.readSize .q (stateAddr s QStreamBind.stateStartField))).setRip (a11.rip + 7#64) = _
        rw [entry.startWord]
        have offset : a11.regs.rax + BitVec.ofNat 64 q.geometry.start = BitVec.ofNat 64 q.slot := by
          rw [show a11.regs.rax = _ from multiplied_value a10]
          exact q.slotWord
        rw [offset]
      have pc12 : a12.rip = base + 50#64 := by
        change a11.rip + 7#64 = _
        rw [pc11, BitVec.add_assoc]
        rfl
      have o11 := observeAt 11 (initial := s) (b := q) (s := a11) (t := a12)
        (by exact entry.loaded) (by exact entry.running) pc11
        (fun eq => False.elim ((by decide : (11 : Fin 20).val ≠ 19) eq)) (by
          change (a11.rip, _) = (base + 43#64, _)
          rw [pc11]
          change (_, [(false, s.regs.rdi + 0#64 + 1312#64, 8)]) = _
          simp only [BitVec.add_zero] <;> rfl) step11
      let a13 := (a12.setFlags (Flags.sub .d (q.live.setWidth 64) 0 a12.flags)).setRip (a12.rip + 5#64)
      have step12 : effect 12 a12 = a13 := by
        change (a12.setFlags (Flags.sub .d (s.mem.readSize .d (s.regs.rdi + BitVec.ofNat 64 q.slot + 4#64))
          0 a12.flags)).setRip (a12.rip + 5#64) = _
        rw [phaseAddress, entry.liveWord hRows]
      have pc13 : a13.rip = base + 55#64 := by
        change a12.rip + 5#64 = _
        rw [pc12, BitVec.add_assoc]
        rfl
      have o12 := observeAt 12 (initial := s) (b := q) (s := a12) (t := a13)
        (by exact entry.loaded) (by exact entry.running) pc12
        (fun eq => False.elim ((by decide : (12 : Fin 20).val ≠ 19) eq)) (by
          change (a12.rip, _) = (base + 50#64, _)
          rw [pc12]
          change (_, [(false, s.regs.rdi + BitVec.ofNat 64 q.slot * 1#64 + 4#64, 4)]) = _
          simp only [BitVec.mul_one, phaseAddress] <;> rfl) step12
      have test13 : Cc.eval .e a13.flags = !decide (q.live ≠ 0#32) := by
        exact phaseFlag q.live a12.flags
      by_cases hActive : q.live ≠ (0 : BitVec 32)
      · let a14 := a13.setRip (a13.rip + 2#64)
        have step13 : effect 13 a13 = a14 := by
          change (if Cc.eval .e a13.flags then a13.setRipChecked (a13.rip + 2#64 + 7#64) else a13.setRip (a13.rip + 2#64)) = _
          rw [test13]
          rw [decide_eq_true (show q.live ≠ 0#32 from hActive)]; rfl
        have pc14 : a14.rip = base + 57#64 := by
          change a13.rip + 2#64 = _
          rw [pc13, BitVec.add_assoc]
          rfl
        have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a14)
          (by exact entry.loaded) (by exact entry.running) pc13
          (fun eq => False.elim ((by decide : (13 : Fin 20).val ≠ 19) eq)) (by
            change (a13.rip, _) = (base + 55#64, _)
            rw [pc13]
            rfl) step13
        let a15 := (a14.setFlags (Flags.sub .q q.handle q.id a14.flags)).setRip (a14.rip + 5#64)
        have step14 : effect 14 a14 = a15 := by
          change (a14.setFlags (Flags.sub .q q.handle
            (s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 q.slot + 16#64)) a14.flags)).setRip (a14.rip + 5#64) = _
          rw [boundAddress, entry.idWord hRows hActive]
        have pc15 : a15.rip = base + 62#64 := by
          change a14.rip + 5#64 = _
          rw [pc14, BitVec.add_assoc]
          rfl
        have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a15)
          (by exact entry.loaded) (by exact entry.running) pc14
          (fun eq => False.elim ((by decide : (14 : Fin 20).val ≠ 19) eq)) (by
            change (a14.rip, _) = (base + 57#64, _)
            rw [pc14]
            change (_, [(false, s.regs.rdi + BitVec.ofNat 64 q.slot * 1#64 + 16#64, 8)]) = _
            simp only [BitVec.mul_one, boundAddress] <;> rfl) step14
        have test15 : Cc.eval .e a15.flags = decide (q.id = q.handle) := by
          exact matchedFlag a14.flags
        by_cases hMatches : (q.id = q.handle)
        · let a17 := a15.setRip (a15.rip + 4#64)
          have step15 : effect 15 a15 = a17 := by
            change (if Cc.eval .e a15.flags then a15.setRipChecked (a15.rip + 2#64 + 2#64) else a15.setRip (a15.rip + 2#64)) = _
            rw [test15]
            have dest : a15.rip + 2#64 + 2#64 = base + 66#64 := by
              rw [pc15, BitVec.add_assoc, BitVec.add_assoc]
              rfl
            rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.hitCanonical]
            have advance : a15.rip + 4#64 = base + 66#64 := by
              rw [pc15, BitVec.add_assoc]
              rfl
            change (if decide (q.id = q.handle) then a15.setRip (base + 66#64)
              else a15.setRip (a15.rip + 2#64)) =
                a15.setRip (a15.rip + 4#64)
            rw [advance]
            simp only [hMatches, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
          have pc17 : a17.rip = base + 66#64 := by
            change a15.rip + 4#64 = _
            rw [pc15, BitVec.add_assoc]
            rfl
          have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a17)
            (by exact entry.loaded) (by exact entry.running) pc15
            (fun eq => False.elim ((by decide : (15 : Fin 20).val ≠ 19) eq)) (by
              change (a15.rip, _) = (base + 62#64, _)
              rw [pc15]
              rfl) step15
          have resultWord : BitVec.ofNat 64 q.result = BitVec.ofNat 64 q.slot := by
            rw [Lookup.result, if_pos hMap, if_pos hRows, if_pos hActive, if_pos hMatches]
          let a18 := ({a17 with mem := referenceMemory s q} : Cpu).setRip (a17.rip + 3#64)
          have step17 : effect 17 a17 = a18 := by
            change ({a17 with mem := s.mem.writeSize .q (outputAddr s) (BitVec.ofNat 64 q.slot)} : Cpu).setRip (a17.rip + 3#64) = _
            rw [← resultWord]
            rfl
          have pc18 : a18.rip = base + 69#64 := by
            change a17.rip + 3#64 = _
            rw [pc17, BitVec.add_assoc]
            rfl
          have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
            (by exact entry.loaded) (by exact entry.running) pc17
            (fun eq => False.elim ((by decide : (17 : Fin 20).val ≠ 19) eq)) (by
              change (a17.rip, _) = (base + 66#64, _)
              rw [pc17]
              change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
              simp only [BitVec.add_zero] <;> rfl) step17
          let a19 := cleared a18
          have step18 : effect 18 a18 = a19 := rfl
          have pc19 : a19.rip = base + 71#64 := by
            change a18.rip + 2#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
            (by exact imageOut entry) (by exact entry.running) pc18
            (fun eq => False.elim ((by decide : (18 : Fin 20).val ≠ 19) eq)) (by
              change (a18.rip, _) = (base + 69#64, _)
              rw [pc18]
              rfl) step18
          let a20 := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
          have step19 : effect 19 a19 = a20 := by
            change (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
            rw [stackOut entry]

          have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
            (by exact imageOut entry) (by exact entry.running) pc19
            (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
              change (a19.rip, _) = (base + 71#64, _)
              rw [pc19]
              rfl) step19
          refine ⟨a20, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
          · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] := by
              rw [path, if_pos hMap, if_pos hRows, if_pos hActive, if_pos hMatches]; rfl
            simp only [callTrace, route, List.map_cons, List.map_nil]
            exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o17 (.next o18 (.next o19 (.done a20)))))))))))))))))))
          · intro r preserve
            cases r <;> first | rfl | (exfalso; apply preserve; simp)
        · let a16 := a15.setRip (a15.rip + 2#64)
          have step15 : effect 15 a15 = a16 := by
            change (if Cc.eval .e a15.flags then a15.setRipChecked (a15.rip + 2#64 + 2#64) else a15.setRip (a15.rip + 2#64)) = _
            rw [test15]
            simp only [hMatches, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;> rfl
          have pc16 : a16.rip = base + 64#64 := by
            change a15.rip + 2#64 = _
            rw [pc15, BitVec.add_assoc]
            rfl
          have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a16)
            (by exact entry.loaded) (by exact entry.running) pc15
            (fun eq => False.elim ((by decide : (15 : Fin 20).val ≠ 19) eq)) (by
              change (a15.rip, _) = (base + 62#64, _)
              rw [pc15]
              rfl) step15
          let a17 := cleared a16
          have step16 : effect 16 a16 = a17 := rfl
          have pc17 : a17.rip = base + 66#64 := by
            change a16.rip + 2#64 = _
            rw [pc16, BitVec.add_assoc]
            rfl
          have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
            (by exact entry.loaded) (by exact entry.running) pc16
            (fun eq => False.elim ((by decide : (16 : Fin 20).val ≠ 19) eq)) (by
              change (a16.rip, _) = (base + 64#64, _)
              rw [pc16]
              rfl) step16
          have resultWord : BitVec.ofNat 64 q.result = 0 := by
            rw [Lookup.result, if_pos hMap, if_pos hRows, if_pos hActive, if_neg hMatches]; rfl
          let a18 := ({a17 with mem := referenceMemory s q} : Cpu).setRip (a17.rip + 3#64)
          have step17 : effect 17 a17 = a18 := by
            change ({a17 with mem := s.mem.writeSize .q (outputAddr s) 0} : Cpu).setRip (a17.rip + 3#64) = _
            rw [← resultWord]
            rfl
          have pc18 : a18.rip = base + 69#64 := by
            change a17.rip + 3#64 = _
            rw [pc17, BitVec.add_assoc]
            rfl
          have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
            (by exact entry.loaded) (by exact entry.running) pc17
            (fun eq => False.elim ((by decide : (17 : Fin 20).val ≠ 19) eq)) (by
              change (a17.rip, _) = (base + 66#64, _)
              rw [pc17]
              change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
              simp only [BitVec.add_zero] <;> rfl) step17
          let a19 := cleared a18
          have step18 : effect 18 a18 = a19 := rfl
          have pc19 : a19.rip = base + 71#64 := by
            change a18.rip + 2#64 = _
            rw [pc18, BitVec.add_assoc]
            rfl
          have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
            (by exact imageOut entry) (by exact entry.running) pc18
            (fun eq => False.elim ((by decide : (18 : Fin 20).val ≠ 19) eq)) (by
              change (a18.rip, _) = (base + 69#64, _)
              rw [pc18]
              rfl) step18
          let a20 := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
          have step19 : effect 19 a19 = a20 := by
            change (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
            rw [stackOut entry]

          have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
            (by exact imageOut entry) (by exact entry.running) pc19
            (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
              change (a19.rip, _) = (base + 71#64, _)
              rw [pc19]
              rfl) step19
          refine ⟨a20, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
          · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by
              simp only [path, if_pos hMap, if_pos hRows, if_pos hActive, if_neg hMatches]; rfl
            simp only [callTrace, route, List.map_cons, List.map_nil]
            exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.next o19 (.done a20))))))))))))))))))))
          · intro r preserve
            cases r <;> first | rfl | (exfalso; apply preserve; simp)
      · let a16 := a13.setRip (a13.rip + 9#64)
        have step13 : effect 13 a13 = a16 := by
          change (if Cc.eval .e a13.flags then a13.setRipChecked (a13.rip + 2#64 + 7#64) else a13.setRip (a13.rip + 2#64)) = _
          rw [test13]
          have dest : a13.rip + 2#64 + 7#64 = base + 64#64 := by
            rw [pc13, BitVec.add_assoc, BitVec.add_assoc]
            rfl
          rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missCanonical]
          have advance : a13.rip + 9#64 = base + 64#64 := by
            rw [pc13, BitVec.add_assoc]
            rfl
          change (if !decide (q.live ≠ 0#32) then a13.setRip (base + 64#64)
            else a13.setRip (a13.rip + 2#64)) =
              a13.setRip (a13.rip + 9#64)
          rw [advance]
          rw [decide_eq_false_iff_not.mpr (show ¬ q.live ≠ 0#32 from hActive)]; rfl
        have pc16 : a16.rip = base + 64#64 := by
          change a13.rip + 9#64 = _
          rw [pc13, BitVec.add_assoc]
          rfl
        have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a16)
          (by exact entry.loaded) (by exact entry.running) pc13
          (fun eq => False.elim ((by decide : (13 : Fin 20).val ≠ 19) eq)) (by
            change (a13.rip, _) = (base + 55#64, _)
            rw [pc13]
            rfl) step13
        let a17 := cleared a16
        have step16 : effect 16 a16 = a17 := rfl
        have pc17 : a17.rip = base + 66#64 := by
          change a16.rip + 2#64 = _
          rw [pc16, BitVec.add_assoc]
          rfl
        have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
          (by exact entry.loaded) (by exact entry.running) pc16
          (fun eq => False.elim ((by decide : (16 : Fin 20).val ≠ 19) eq)) (by
            change (a16.rip, _) = (base + 64#64, _)
            rw [pc16]
            rfl) step16
        have resultWord : BitVec.ofNat 64 q.result = 0 := by
          rw [Lookup.result, if_pos hMap, if_pos hRows, if_neg hActive]; rfl
        let a18 := ({a17 with mem := referenceMemory s q} : Cpu).setRip (a17.rip + 3#64)
        have step17 : effect 17 a17 = a18 := by
          change ({a17 with mem := s.mem.writeSize .q (outputAddr s) 0} : Cpu).setRip (a17.rip + 3#64) = _
          rw [← resultWord]
          rfl
        have pc18 : a18.rip = base + 69#64 := by
          change a17.rip + 3#64 = _
          rw [pc17, BitVec.add_assoc]
          rfl
        have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
          (by exact entry.loaded) (by exact entry.running) pc17
          (fun eq => False.elim ((by decide : (17 : Fin 20).val ≠ 19) eq)) (by
            change (a17.rip, _) = (base + 66#64, _)
            rw [pc17]
            change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
            simp only [BitVec.add_zero] <;> rfl) step17
        let a19 := cleared a18
        have step18 : effect 18 a18 = a19 := rfl
        have pc19 : a19.rip = base + 71#64 := by
          change a18.rip + 2#64 = _
          rw [pc18, BitVec.add_assoc]
          rfl
        have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
          (by exact imageOut entry) (by exact entry.running) pc18
          (fun eq => False.elim ((by decide : (18 : Fin 20).val ≠ 19) eq)) (by
            change (a18.rip, _) = (base + 69#64, _)
            rw [pc18]
            rfl) step18
        let a20 := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
        have step19 : effect 19 a19 = a20 := by
          change (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
          rw [stackOut entry]

        have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
          (by exact imageOut entry) (by exact entry.running) pc19
          (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
            change (a19.rip, _) = (base + 71#64, _)
            rw [pc19]
            rfl) step19
        refine ⟨a20, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
        · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19] := by
            rw [path, if_pos hMap, if_pos hRows, if_neg hActive]; rfl
          simp only [callTrace, route, List.map_cons, List.map_nil]
          exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o16 (.next o17 (.next o18 (.next o19 (.done a20))))))))))))))))))
        · intro r preserve
          cases r <;> first | rfl | (exfalso; apply preserve; simp)
    · let a16 := a9.setRip (a9.rip + 30#64)
      have step9 : effect 9 a9 = a16 := by
        change (if Cc.eval .ae a9.flags then a9.setRipChecked (a9.rip + 2#64 + 28#64) else a9.setRip (a9.rip + 2#64)) = _
        rw [test9]
        have dest : a9.rip + 2#64 + 28#64 = base + 64#64 := by
          rw [pc9, BitVec.add_assoc, BitVec.add_assoc]
          rfl
        rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missCanonical]
        have advance : a9.rip + 30#64 = base + 64#64 := by
          rw [pc9, BitVec.add_assoc]
          rfl
        change (if !decide (q.index.toNat < q.geometry.count) then a9.setRip (base + 64#64)
          else a9.setRip (a9.rip + 2#64)) =
            a9.setRip (a9.rip + 30#64)
        rw [advance]
        simp only [hRows, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
      have pc16 : a16.rip = base + 64#64 := by
        change a9.rip + 30#64 = _
        rw [pc9, BitVec.add_assoc]
        rfl
      have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a16)
        (by exact entry.loaded) (by exact entry.running) pc9
        (fun eq => False.elim ((by decide : (9 : Fin 20).val ≠ 19) eq)) (by
          change (a9.rip, _) = (base + 34#64, _)
          rw [pc9]
          rfl) step9
      let a17 := cleared a16
      have step16 : effect 16 a16 = a17 := rfl
      have pc17 : a17.rip = base + 66#64 := by
        change a16.rip + 2#64 = _
        rw [pc16, BitVec.add_assoc]
        rfl
      have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
        (by exact entry.loaded) (by exact entry.running) pc16
        (fun eq => False.elim ((by decide : (16 : Fin 20).val ≠ 19) eq)) (by
          change (a16.rip, _) = (base + 64#64, _)
          rw [pc16]
          rfl) step16
      have resultWord : BitVec.ofNat 64 q.result = 0 := by
        simp only [Lookup.result, if_pos hMap, if_neg hRows]; rfl
      let a18 := ({a17 with mem := referenceMemory s q} : Cpu).setRip (a17.rip + 3#64)
      have step17 : effect 17 a17 = a18 := by
        change ({a17 with mem := s.mem.writeSize .q (outputAddr s) 0} : Cpu).setRip (a17.rip + 3#64) = _
        rw [← resultWord]
        rfl
      have pc18 : a18.rip = base + 69#64 := by
        change a17.rip + 3#64 = _
        rw [pc17, BitVec.add_assoc]
        rfl
      have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
        (by exact entry.loaded) (by exact entry.running) pc17
        (fun eq => False.elim ((by decide : (17 : Fin 20).val ≠ 19) eq)) (by
          change (a17.rip, _) = (base + 66#64, _)
          rw [pc17]
          change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
          simp only [BitVec.add_zero] <;> rfl) step17
      let a19 := cleared a18
      have step18 : effect 18 a18 = a19 := rfl
      have pc19 : a19.rip = base + 71#64 := by
        change a18.rip + 2#64 = _
        rw [pc18, BitVec.add_assoc]
        rfl
      have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
        (by exact imageOut entry) (by exact entry.running) pc18
        (fun eq => False.elim ((by decide : (18 : Fin 20).val ≠ 19) eq)) (by
          change (a18.rip, _) = (base + 69#64, _)
          rw [pc18]
          rfl) step18
      let a20 := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
      have step19 : effect 19 a19 = a20 := by
        change (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
        rw [stackOut entry]

      have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
        (by exact imageOut entry) (by exact entry.running) pc19
        (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
          change (a19.rip, _) = (base + 71#64, _)
          rw [pc19]
          rfl) step19
      refine ⟨a20, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
      · have route : path q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19] := by
          simp only [path, if_pos hMap, if_neg hRows]; rfl
        simp only [callTrace, route, List.map_cons, List.map_nil]
        exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o16 (.next o17 (.next o18 (.next o19 (.done a20))))))))))))))
      · intro r preserve
        cases r <;> first | rfl | (exfalso; apply preserve; simp)
  · let a16 := a4.setRip (a4.rip + 48#64)
    have step4 : effect 4 a4 = a16 := by
      change (if Cc.eval .ae a4.flags then a4.setRipChecked (a4.rip + 2#64 + 46#64) else a4.setRip (a4.rip + 2#64)) = _
      rw [test4]
      have dest : a4.rip + 2#64 + 46#64 = base + 64#64 := by
        rw [pc4, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [dest, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.missCanonical]
      have advance : a4.rip + 48#64 = base + 64#64 := by
        rw [pc4, BitVec.add_assoc]
        rfl
      change (if !decide (q.key < q.geometry.count) then a4.setRip (base + 64#64)
        else a4.setRip (a4.rip + 2#64)) =
          a4.setRip (a4.rip + 48#64)
      rw [advance]
      simp only [hMap, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false]
    have pc16 : a16.rip = base + 64#64 := by
      change a4.rip + 48#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a16)
      (by exact entry.loaded) (by exact entry.running) pc4
      (fun eq => False.elim ((by decide : (4 : Fin 20).val ≠ 19) eq)) (by
        change (a4.rip, _) = (base + 16#64, _)
        rw [pc4]
        rfl) step4
    let a17 := cleared a16
    have step16 : effect 16 a16 = a17 := rfl
    have pc17 : a17.rip = base + 66#64 := by
      change a16.rip + 2#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
      (by exact entry.loaded) (by exact entry.running) pc16
      (fun eq => False.elim ((by decide : (16 : Fin 20).val ≠ 19) eq)) (by
        change (a16.rip, _) = (base + 64#64, _)
        rw [pc16]
        rfl) step16
    have resultWord : BitVec.ofNat 64 q.result = 0 := by
      simp only [Lookup.result, if_neg hMap]; rfl
    let a18 := ({a17 with mem := referenceMemory s q} : Cpu).setRip (a17.rip + 3#64)
    have step17 : effect 17 a17 = a18 := by
      change ({a17 with mem := s.mem.writeSize .q (outputAddr s) 0} : Cpu).setRip (a17.rip + 3#64) = _
      rw [← resultWord]
      rfl
    have pc18 : a18.rip = base + 69#64 := by
      change a17.rip + 3#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := a18)
      (by exact entry.loaded) (by exact entry.running) pc17
      (fun eq => False.elim ((by decide : (17 : Fin 20).val ≠ 19) eq)) (by
        change (a17.rip, _) = (base + 66#64, _)
        rw [pc17]
        change (_, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
        simp only [BitVec.add_zero] <;> rfl) step17
    let a19 := cleared a18
    have step18 : effect 18 a18 = a19 := rfl
    have pc19 : a19.rip = base + 71#64 := by
      change a18.rip + 2#64 = _
      rw [pc18, BitVec.add_assoc]
      rfl
    have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
      (by exact imageOut entry) (by exact entry.running) pc18
      (fun eq => False.elim ((by decide : (18 : Fin 20).val ≠ 19) eq)) (by
        change (a18.rip, _) = (base + 69#64, _)
        rw [pc18]
        rfl) step18
    let a20 := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have step19 : effect 19 a19 = a20 := by
      change (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip ((referenceMemory s q).readSize .q s.regs.rsp) = _
      rw [stackOut entry]

    have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := a20)
      (by exact imageOut entry) (by exact entry.running) pc19
      (by intro _; change canonical ((referenceMemory s q).readSize .q s.regs.rsp) = true; rw [stackOut entry]; exact entry.returnCanonical) (by
        change (a19.rip, _) = (base + 71#64, _)
        rw [pc19]
        rfl) step19
    refine ⟨a20, ?_, rfl, rfl, rfl, entry.running, rfl, rfl, rfl, ?_⟩
    · have route : path q = [0, 1, 2, 3, 4, 16, 17, 18, 19] := by
        simp only [path, if_neg hMap]; rfl
      simp only [callTrace, route, List.map_cons, List.map_nil]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o16 (.next o17 (.next o18 (.next o19 (.done a20)))))))))
    · intro r preserve
      cases r <;> first | rfl | (exfalso; apply preserve; simp)

end Libp2p.QStreamOf.X86_64
