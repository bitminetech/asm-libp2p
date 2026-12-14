import Proofs.NoiseOutARM64Path

namespace Libp2p.NoiseOut.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry read64_write64_disjoint ambient)

private theorem remaining (s : State) (valid : Valid (lengths s)) :
    (768#64 - used s).toNat = capacity - (used s).toNat := by
  have bound : (used s).toNat ≤ 768 := valid.usedWithin
  simp only [capacity, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have below := (used s).isLt
  omega

theorem choose_shortage (s : State) (valid : Valid (lengths s)) :
    ((compareFlags (wanted s) (768 - used s)).c &&
      !(compareFlags (wanted s) (768 - used s)).z) = !fits s := by
  rw [compare_carry, compare_z]
  change (decide ((768#64 - used s).toNat ≤ (wanted s).toNat) &&
    !(wanted s == 768#64 - used s)) = !decide ((wanted s).toNat ≤ capacity - (used s).toNat)
  have equality : (wanted s == 768#64 - used s) =
      decide ((wanted s).toNat = (768#64 - used s).toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [equality, remaining s valid]
  generalize (wanted s).toNat = value
  generalize capacity - (used s).toNat = available
  rcases Nat.lt_trichotomy value available with lt | eq | gt
  · simp [show ¬ available ≤ value by omega, show value ≤ available by omega]
  · subst value
    simp
  · simp [show available ≤ value by omega, show value ≠ available by omega,
      show ¬ value ≤ available by omega]

theorem expected_on_success (s : State) (valid : Valid (lengths s)) (fit : fits s = true) :
    expectedStatus s = 0 ∧
      expectedMemory s = (if transport s then s.mem.write64 (s.readReg64 .x0 + 152) (used s + wanted s)
        else (s.mem.write64 (s.readReg64 .x0 + 152) (used s + wanted s)).write64
          (s.readReg64 .x0 + 1624) (used s + wanted s)).write64 (s.readReg64 .x2) (used s) := by
  have small : (wanted s).toNat ≤ capacity - (used s).toNat := of_decide_eq_true fit
  have before : (used s).toNat ≤ capacity := valid.usedWithin
  have sum : (used s).toNat + (wanted s).toNat ≤ capacity := by omega
  have spec : result s =
      .reserved (used s).toNat
        ⟨(used s).toNat + (wanted s).toNat,
          if transport s then (raw s).toNat else (used s).toNat + (wanted s).toNat⟩ := by
    simp [result, reserve, lengths, sum]
  unfold expectedStatus expectedMemory
  rw [spec]
  cases transport s <;> simp [BitVec.ofNat_add]

theorem expected_on_shortage (s : State) (valid : Valid (lengths s)) (fit : fits s = false) :
    expectedStatus s = 1 ∧ expectedMemory s = s.mem := by
  have excess : capacity - (used s).toNat < (wanted s).toNat :=
    Nat.lt_of_not_ge (of_decide_eq_false fit)
  have spec : result s = .full := shortage (lengths s) (transport s) (wanted s).toNat valid excess
  simp [expectedStatus, expectedMemory, spec]

private theorem advance_eq (s : State) : s.advancePC = s.setPC (s.pc + 4) := rfl
private theorem pc_advance (s : State) : s.advancePC.pc = s.pc + 4 := rfl
private theorem pc_write (s : State) (r : Reg) (v : Word) : (s.writeReg64 r v).pc = s.pc := by
  cases r <;> rfl
private theorem pc_flags (s : State) (p : PState) : (s.setPState p).pc = s.pc := rfl
private theorem pc_mem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
private theorem pc_set (s : State) (pc : Word) : (s.setPC pc).pc = pc := rfl

private theorem step8Mem (s : State) : (stepEffect s 8).mem = s.mem := rfl
private theorem step9Mem (s : State) : (stepEffect s 9).mem = s.mem := rfl
private theorem step8Status (s : State) : (stepEffect s 8).status = s.status := rfl
private theorem step9Status (s : State) : (stepEffect s 9).status = s.status := rfl

private def branchRaw (k : State) (pc : Word) (transport : Bool) : State :=
  k.setPC (pc + if transport then 48 else 44)

private def commitRaw (k : State) (pc : Word) (transport : Bool) : State :=
  let l := branchRaw k pc transport
  if transport then l else stepEffect l 11

private theorem commitRaw_regs (k : State) (pc : Word) (transport : Bool) :
    (commitRaw k pc transport).regs = k.regs := by cases transport <;> rfl

private theorem commitRaw_status (k : State) (pc : Word) (transport : Bool) :
    (commitRaw k pc transport).status = k.status := by cases transport <;> rfl

private theorem step11_mem (s : State) : (stepEffect s 11).mem =
    s.mem.write64 (s.readReg64 .x0 + 1624) (s.readReg64 x4) := rfl

private theorem setPC_mem (s : State) (pc : Word) : (s.setPC pc).mem = s.mem := rfl
private theorem setPC_read (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := by cases r <;> rfl

private theorem commitRaw_mem (k : State) (pc : Word) (transport : Bool) :
    (commitRaw k pc transport).mem =
      if transport then k.mem else k.mem.write64 (k.readReg64 .x0 + 1624) (k.readReg64 x4) := by
  cases transport <;> simp only [commitRaw, branchRaw, Bool.false_eq_true, if_false, if_true,
    step11_mem, setPC_mem, setPC_read]

private theorem commitRaw_pc (k : State) (pc : Word) (transport : Bool) :
    (commitRaw k pc transport).pc = pc + 48 := by
  cases transport <;> simp only [commitRaw, branchRaw, Bool.false_eq_true, if_false, if_true,
    stepEffect, pc_advance, pc_mem, pc_set, BitVec.add_assoc] <;> rfl

private theorem step12_status (m : State) : (stepEffect m 12).status = m.status := rfl
private theorem step13_status (m : State) : (stepEffect m 13).status = m.status := rfl
private theorem step14_status (m : State) : (stepEffect m 14).status = m.status := rfl
private theorem step13_mem (m : State) : (stepEffect m 13).mem = m.mem := rfl

private theorem route_cons {base : Word} {initial before after final : State} {i : Nat} {tail : List Nat}
    (position : i < 17) (image : HasImage base before.mem) (running : before.status = .Running)
    (pc : before.pc = base + BitVec.ofNat 64 (4*i))
    (allowed : grant before instructions[i]!)
    (event : observe before instructions[i]! = eventAt base initial i)
    (effect : stepEffect before i = after)
    (route : Route base initial after tail final) : Route base initial before (i :: tail) final := by
  rw [← effect] at route
  exact .visit position image running pc allowed event route

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem actualRoute (base : Word) (s : State) (entry : Entry base s) :
    ∃ final, Route base s s (path s) final ∧ final.pc = s.readReg64 .lr ∧
      final.readReg64 .x0 = expectedStatus s ∧ final.mem = expectedMemory s ∧
      final.sp = s.sp ∧ final.status = .Running ∧ ambient final = ambient s ∧
      ∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] → final.regs.read i = s.regs.read i := by
  let a := stepEffect s 0
  let b := stepEffect a 1
  let c := stepEffect b 2
  let d := stepEffect c 3
  let e := stepEffect d 4
  have pcFor (offset : Word) : s.pc + offset = base + offset := by rw [entry.pc]
  have compare : e.pstate = compareFlags (wanted s) (768 - used s) := rfl
  have branch : (e.pstate.c && !e.pstate.z) = !fits s := by
    rw [compare, choose_shortage s entry.valid]
  have common {suffix : List Nat} {final : State}
      (rest : Route base s (stepEffect e 5) suffix final) :
      Route base s s ([0, 1, 2, 3, 4, 5] ++ suffix) final := by
    have input : grant a instructions[1]! := by
      change s.mem.canRead (s.readReg64 .x1 + 0) 8 = true
      simpa using entry.inputReadable
    have pc0 : s.pc = base + 0#64 := by simpa using entry.pc
    refine route_cons (by decide) entry.loaded entry.running pc0 entry.usedReadable ?_ rfl ?_
    change (s.pc, _) = _
    rw [pc0]
    rfl
    have pc1 : a.pc = base + 4 := by
      simp only [a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
        pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
    refine route_cons (by decide) entry.loaded entry.running pc1 input ?_ rfl ?_
    change (a.pc, _) = _
    rw [pc1]
    change (base + 4, some (false, s.readReg64 .x1 + 0, 8)) = _
    simp [eventAt]
    have pc2 : b.pc = base + 8 := by
      simp only [b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
        pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
    refine route_cons (by decide) entry.loaded entry.running pc2 trivial ?_ rfl ?_
    change (b.pc, _) = _
    rw [pc2]
    rfl
    have pc3 : c.pc = base + 12 := by
      simp only [c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
        pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
    refine route_cons (by decide) entry.loaded entry.running pc3 trivial ?_ rfl ?_
    change (c.pc, _) = _
    rw [pc3]
    rfl
    have pc4 : d.pc = base + 16 := by
      simp only [d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
        pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
    refine route_cons (by decide) entry.loaded entry.running pc4 trivial ?_ rfl ?_
    change (d.pc, _) = _
    rw [pc4]
    rfl
    have pc5 : e.pc = base + 20 := by
      simp only [e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
        pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
    refine route_cons (by decide) entry.loaded entry.running pc5 trivial ?_ rfl rest
    change (e.pc, _) = _
    rw [pc5]
    rfl

  cases fit : fits s with
  | false =>
    have taken : stepEffect e 5 = e.setPC (s.pc + 60) := by
      change (if e.pstate.c && !e.pstate.z then _ else _) = _
      rw [branch, fit]
      simp only [Bool.not_false, if_true, e, d, c, b, a, stepEffect, load, write, pc_advance,
        pc_write, pc_flags, BitVec.add_assoc]
      rfl
    let f := e.setPC (s.pc + 60)
    let g := stepEffect f 15
    let final := stepEffect g 16
    have ref := expected_on_shortage s entry.valid fit
    refine ⟨final, ?_, rfl, ?_, ?_, rfl, entry.running, rfl, ?_⟩
    · simp only [path, fit, Bool.false_eq_true, if_false]
      apply common
      rw [taken]
      have pc15 : f.pc = base + 60 := by
        simp only [f, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
      refine route_cons (by decide) entry.loaded entry.running pc15 trivial ?_ rfl ?_
      change (f.pc, _) = _
      rw [pc15]
      rfl
      have pc16 : g.pc = base + 64 := by
        simp only [g, f, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc, BitVec.add_zero] <;> rfl
      refine route_cons (by decide) entry.loaded entry.running pc16 trivial ?_ rfl (.endRoute _)
      change (g.pc, _) = _
      rw [pc16]
      rfl

    · rw [ref.1]
      rfl
    · rw [ref.2]
      rfl
    · intro i unaffected
      have not0 : i ≠ 0#5 := fun eq => unaffected (by simp [eq])
      have not3 : i ≠ 3#5 := fun eq => unaffected (by simp [eq])
      have not4 : i ≠ 4#5 := fun eq => unaffected (by simp [eq])
      have not5 : i ≠ 5#5 := fun eq => unaffected (by simp [eq])
      change (((((s.regs.write 3 (used s)).write 4 (wanted s)).write 5 768).write 5 (768 - used s)).write 0 1).read i = _
      simp [RegFile.read, RegFile.write, not0, not3, not4, not5]
  | true =>
    have fallThrough : stepEffect e 5 = e.advancePC := by
      change (if e.pstate.c && !e.pstate.z then _ else _) = _
      rw [branch, fit]
      rfl
    let f := e.advancePC
    let g := stepEffect f 6
    let h := stepEffect g 7
    let j := stepEffect h 8
    let k := stepEffect j 9
    let writeUsed := s.mem.write64 (s.readReg64 .x0 + 152) (used s + wanted s)
    have sameMem : h.mem = writeUsed := rfl
    have flagRead : h.mem.read64 (s.readReg64 .x0 + 8) = flags s := by
      rw [sameMem]
      exact read64_write64_disjoint s.mem _ _ _ (flagsApart (s.readReg64 .x0))
    have flagPermission : h.mem.canRead (s.readReg64 .x0 + 8) 8 = true := by
      rw [sameMem, write64_readable _ _ _ _ (flagsApart (s.readReg64 .x0))]
      exact entry.flagsReadable
    have checkTransport : (!k.pstate.z) = transport s := by
      change (!(h.mem.read64 (s.readReg64 .x0 + 8) &&& 64 == 0)) = transport s
      rw [flagRead]
      rfl
    have usedImage : HasImage base h.mem := write_loaded _ entry.loaded
      (writes_in_code_apart (code_conn_field entry.codeConn 152 (by decide)))
    have jMem : j.mem = h.mem := step8Mem h
    have kMem : k.mem = h.mem := (step9Mem j).trans jMem
    have jImage : HasImage base j.mem := by rw [jMem]; exact usedImage
    have kImage : HasImage base k.mem := by rw [kMem]; exact usedImage
    have jStatus : j.status = .Running := (step8Status h).trans entry.running
    have kStatus : k.status = .Running := (step9Status j).trans jStatus
    have rest {tail : List Nat} {final : State}
        (suffix : Route base s (stepEffect k 10) tail final) :
        Route base s (stepEffect e 5) ([6, 7, 8, 9, 10] ++ tail) final := by
      rw [fallThrough]
      have pc6 : f.pc = base + 24 := by
        simp only [f, e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc] <;> rfl
      refine route_cons (before := f) (after := (g)) (i := 6) (by decide) entry.loaded entry.running pc6 trivial ?_ rfl ?_
      change (f.pc, _) = _
      rw [pc6]
      rfl
      have pc7 : g.pc = base + 28 := by
        simp only [g, f, e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc] <;> rfl
      refine route_cons (before := g) (after := (h)) (i := 7) (by decide) entry.loaded entry.running pc7 entry.usedWritable ?_ rfl ?_
      change (g.pc, _) = _
      rw [pc7]
      rfl
      have pc8 : h.pc = base + 32 := by
        simp only [h, g, f, e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc] <;> rfl
      refine route_cons (before := h) (after := (j)) (i := 8) (by decide) usedImage entry.running pc8 flagPermission ?_ rfl ?_
      change (h.pc, _) = _
      rw [pc8]
      rfl
      have pc9 : j.pc = base + 36 := by
        simp only [j, h, g, f, e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc] <;> rfl
      refine route_cons (before := j) (after := (k)) (i := 9) (by decide) jImage jStatus pc9 trivial ?_ rfl ?_
      change (j.pc, _) = _
      rw [pc9]
      rfl
      have pc10 : k.pc = base + 40 := by
        simp only [k, j, h, g, f, e, d, c, b, a, stepEffect, load, write, pc_advance, pc_write, pc_flags, pc_mem,
          pc_set, entry.pc, BitVec.add_assoc] <;> rfl
      refine route_cons (before := k) (after := (stepEffect k 10)) (i := 10) (by decide) kImage kStatus pc10 trivial ?_ rfl suffix
      change (k.pc, _) = _
      rw [pc10]
      rfl

    let l := branchRaw k s.pc (transport s)
    let m := commitRaw k s.pc (transport s)
    let n := stepEffect m 12
    let r := stepEffect n 13
    let final := stepEffect r 14
    have testBranch : stepEffect k 10 = l := by
      change (if !k.pstate.z then _ else _) = _
      rw [checkTransport]
      unfold l branchRaw
      have here : k.pc = s.pc + 40 := by
        simp only [k, j, h, g, f, e, d, c, b, a, stepEffect, load, write,
          pc_advance, pc_write, pc_flags, pc_mem, BitVec.add_assoc]
        rfl
      have jump : k.pc + 8 = s.pc + 48 := by rw [here, BitVec.add_assoc]; rfl
      have next : k.pc + 4 = s.pc + 44 := by rw [here, BitVec.add_assoc]; rfl
      rw [advance_eq k, jump, next]
      cases transport s <;> rfl
    have ref := expected_on_success s entry.valid fit
    have mMem : m.mem = (if transport s then writeUsed
        else writeUsed.write64 (s.readReg64 .x0 + 1624) (used s + wanted s)) := by
      rw [show m.mem = (commitRaw k s.pc (transport s)).mem by rfl, commitRaw_mem,
        kMem, sameMem]
      rfl
    have mRegs : m.regs = k.regs := commitRaw_regs k s.pc (transport s)
    have mOutput : m.readReg64 .x2 = s.readReg64 .x2 := by
      change m.regs.read 2 = s.regs.read 2
      rw [mRegs]
      rfl
    have mStatus : m.status = .Running := (commitRaw_status k s.pc (transport s)).trans kStatus
    have mImage : HasImage base m.mem := by
      rw [mMem]
      cases v : transport s
      · simp only [Bool.false_eq_true, if_false]
        apply write_loaded
        · rw [← sameMem]
          exact usedImage
        · exact writes_in_code_apart (code_conn_field entry.codeConn 1624 (by decide))
      · simp only [if_true]
        rw [← sameMem]
        exact usedImage
    have tailRoute : Route base s m [12, 13, 14] final := by
      have mPC : m.pc = base + 48 := (commitRaw_pc k s.pc (transport s)).trans (pcFor 48)
      have mWrite : m.mem.canWrite (s.readReg64 .x2) 8 = true := by
        rw [mMem]
        cases transport s <;> simpa only [Bool.false_eq_true, if_false, if_true,
          writeUsed, Memory.canWrite, write64_perms] using entry.outputWritable
      have outputGrant : grant m instructions[12]! := by
        change m.mem.canWrite (m.readReg64 .x2 + 0#64) 8 = true
        simpa [mOutput] using mWrite
      refine route_cons (before := m) (after := (n)) (i := 12) (by decide) mImage mStatus mPC outputGrant ?_ rfl ?_
      · change (m.pc, some (true, m.readReg64 .x2 + 0, 8)) = _
        rw [mPC, mOutput]
        simp [eventAt]
      have nImage : HasImage base n.mem := by
        change HasImage base (m.mem.write64 (m.readReg64 .x2) (m.readReg64 x3))
        rw [mOutput]
        exact write_loaded _ mImage (writes_in_code_apart entry.codeOutput)
      have nPC : n.pc = base + 52 := by
        simp only [n, stepEffect, pc_advance, pc_mem, mPC, BitVec.add_assoc]
        rfl
      refine route_cons (before := n) (after := (r)) (i := 13) (by decide) nImage ((step12_status m).trans mStatus) nPC trivial ?_ rfl ?_
      · change (n.pc, _) = _
        rw [nPC]
        rfl
      have rPC : r.pc = base + 56 := by
        simp only [r, stepEffect, write, pc_advance, pc_write, nPC, BitVec.add_assoc]
        rfl
      refine route_cons (before := r) (after := (final)) (i := 14) (by decide) (by rw [show r.mem = n.mem from step13_mem n]; exact nImage)
        ((step13_status n).trans ((step12_status m).trans mStatus)) rPC trivial ?_ rfl (.endRoute _)
      change (r.pc, _) = _
      rw [rPC]
      rfl
    refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [path, fit, if_true]
      apply common
      apply rest
      rw [testBranch]
      cases active : transport s
      · have writeRaw : grant l instructions[11]! := by
          change writeUsed.canWrite (s.readReg64 .x0 + 1624) 8 = true
          simpa only [writeUsed, Memory.canWrite, write64_perms] using entry.rawWritable
        have rawPC : l.pc = base + 44 := by simp [l, branchRaw, active, pc_set, entry.pc]
        refine route_cons (before := l) (after := (m)) (i := 11) (by decide) usedImage entry.running rawPC writeRaw ?_ ?_ tailRoute
        · change (l.pc, some (true, s.readReg64 .x0 + 1624, 8)) = _
          rw [rawPC]
          rfl
        · simp [m, l, commitRaw, active]
      · simpa only [m, l, commitRaw, active, if_true] using tailRoute
    · cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
        Bool.false_eq_true, if_false] <;> rfl
    · rw [ref.1]
      cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
        Bool.false_eq_true, if_false] <;> rfl
    · rw [ref.2]
      change m.mem.write64 (m.readReg64 .x2) (m.readReg64 x3) = _
      rw [mOutput, mMem]
      have savedUsed : m.readReg64 x3 = used s := by
        change m.regs.read 3 = used s
        rw [mRegs]
        rfl
      rw [savedUsed]
    · cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
        Bool.false_eq_true, if_false] <;> rfl
    · cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
        Bool.false_eq_true, if_false] <;> exact entry.running
    · cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
        Bool.false_eq_true, if_false] <;> rfl
    · intro reg unaffected
      have not0 : reg ≠ 0#5 := fun eq => unaffected (by simp [eq])
      have not3 : reg ≠ 3#5 := fun eq => unaffected (by simp [eq])
      have not4 : reg ≠ 4#5 := fun eq => unaffected (by simp [eq])
      have not5 : reg ≠ 5#5 := fun eq => unaffected (by simp [eq])
      have same : final.regs = (k.regs.write 0 0) := by
        cases active : transport s <;> simp only [final, r, n, m, l, commitRaw, branchRaw, active, if_true,
          Bool.false_eq_true, if_false] <;> rfl
      rw [same]
      change (((((((s.regs.write 3 (used s)).write 4 (wanted s)).write 5 768).write 5
        (768 - used s)).write 4 (used s + wanted s)).write 5
          (writeUsed.read64 (s.readReg64 .x0 + 8))).write 0 0).read reg = _
      simp [RegFile.read, RegFile.write, not0, not3, not4, not5]

end Libp2p.NoiseOut.ARM64
