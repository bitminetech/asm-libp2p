import Proofs.NoiseOutX86_64Path

namespace Libp2p.NoiseOut.X86_64

open X86

private theorem remaining (s : Cpu) (valid : Valid (lengths s)) :
    (768#64 - used s).toNat = capacity - (used s).toNat := by
  have bound : (used s).toNat ≤ 768 := valid.usedWithin
  simp only [capacity, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have below := (used s).isLt
  omega

theorem choose_shortage (s : Cpu) (valid : Valid (lengths s)) (f : Flags) :
    Cc.eval .a (Flags.sub .q (wanted s) (768 - used s) f) = !fits s := by
  rw [Libp2p.ShellSize.X86_64.condition_above]
  change decide ((768#64 - used s).toNat < (wanted s).toNat) = !decide ((wanted s).toNat ≤ capacity - (used s).toNat)
  rw [remaining s valid]
  generalize (wanted s).toNat = w
  generalize capacity - (used s).toNat = r
  by_cases le : w ≤ r
  · simp [le, show ¬ r < w by omega]
  · simp [le, show r < w by omega]

theorem expected_on_success (s : Cpu) (valid : Valid (lengths s)) (fit : fits s = true) :
    expectedStatus s = 0 ∧
      expectedMemory s = (if transport s then s.mem.writeSize .q (s.regs.rdi + 152) (used s + wanted s)
        else (s.mem.writeSize .q (s.regs.rdi + 152) (used s + wanted s)).writeSize .q
          (s.regs.rdi + 1624) (used s + wanted s)).writeSize .q (s.regs.rdx) (used s) := by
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

theorem expected_on_shortage (s : Cpu) (valid : Valid (lengths s)) (fit : fits s = false) :
    expectedStatus s = 1 ∧ expectedMemory s = s.mem := by
  have excess : capacity - (used s).toNat < (wanted s).toNat :=
    Nat.lt_of_not_ge (of_decide_eq_false fit)
  have spec : result s = .full := shortage (lengths s) (transport s) (wanted s).toNat valid excess
  simp [expectedStatus, expectedMemory, spec]


private theorem route_cons {base : Val} {initial before after final : Cpu}
    {i : Nat} {rest : List Nat}
    (position : i < 16) (running : before.ms = none) (image : ImageLoaded base before.mem)
    (pc : before.rip = base + BitVec.ofNat 64 offsets[i])
    (capBranch : i = 5 → canonical (before.rip + 2 + 33) = true)
    (transportBranch : i = 9 → canonical (before.rip + 2 + 7) = true)
    (returning : i = 13 ∨ i = 15 → canonical (before.mem.readSize .q before.regs.rsp) = true)
    (event : observation before instructions[i] = eventAt base initial i)
    (state : effect i before = after)
    (tail : Route base initial after rest final) :
    Route base initial before (i :: rest) final := by
  rw [← state] at tail
  exact .visit position running image pc capBranch transportBranch returning event tail

private theorem ripSet (s : Cpu) (pc : Val) : (s.setRip pc).rip = pc := rfl
private theorem readAfterTest (s : Cpu) : (testFlags s).mem = s.mem := rfl
private theorem statusAfterTest (s : Cpu) : (testFlags s).ms = s.ms := rfl

private theorem storeRawMem (x : Cpu) :
    (effect 10 x).mem = x.mem.writeSize .q (x.regs.rdi + 1624) x.regs.rcx := rfl

private theorem storeOutputMem (x : Cpu) :
    (effect 11 x).mem = x.mem.writeSize .q x.regs.rdx x.regs.r8 := rfl

private theorem finalRip (x : Cpu) : (effect 13 x).rip = x.mem.readSize .q x.regs.rsp := rfl
private theorem finalMem (x : Cpu) : (effect 13 x).mem = x.mem := rfl
private theorem finalStack (x : Cpu) : (effect 13 x).regs.rsp = x.regs.rsp + 8 := rfl

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
private theorem returnTail (base : Val) (s l : Cpu) (entry : Entry base s)
    (loaded : ImageLoaded base l.mem) (atSite : l.rip = base + 50) (running : l.ms = none)
    (sp : l.regs.rsp = s.regs.rsp) (out : l.regs.rdx = s.regs.rdx) (old : l.regs.r8 = used s)
    (saved : l.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    let final := effect 13 (effect 12 (effect 11 l))
    Route base s l [11, 12, 13] final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rax = 0 ∧
      final.mem = l.mem.writeSize .q s.regs.rdx (used s) ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none := by
  let m := effect 11 l
  let n := effect 12 m
  let final := effect 13 n
  have mMem : m.mem = l.mem.writeSize .q s.regs.rdx (used s) := by
    refine (storeOutputMem l).trans ?_
    rw [out, old]
  have nMem : n.mem = m.mem := rfl
  have loadedM : ImageLoaded base m.mem := by
    rw [mMem]
    exact writeLeavesImage loaded (output_code entry)
  have loadedN : ImageLoaded base n.mem := by rw [nMem]; exact loadedM
  have nSP : n.regs.rsp = l.regs.rsp := rfl
  have stackN : n.mem.readSize .q n.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [nSP, sp, nMem, mMem, writeLeavesWord (output_stack entry), saved]
  refine ⟨?_, (finalRip n).trans stackN, rfl, (finalMem n).trans (nMem.trans mMem),
    (finalStack n).trans (congrArg (· + 8) (nSP.trans sp)), running⟩
  · refine route_cons (before := l) (after := m) (i := 11) (by decide) running loaded atSite
      (by intro bad; omega) (by intro bad; omega) (by rintro (bad | bad) <;> omega) ?_ rfl ?_
    change (l.rip, _) = _
    rw [atSite]
    simp [instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, eventAt, offsets, out]
    have p12 : m.rip = base + 53 := by
      change l.rip + 3#64 = _
      rw [atSite, BitVec.add_assoc]
      rfl
    refine route_cons (before := m) (after := n) (i := 12) (by decide) running loadedM p12
      (by intro bad; omega) (by intro bad; omega) (by rintro (bad | bad) <;> omega) ?_ rfl ?_
    change (m.rip, _) = _
    rw [p12]
    rfl
    have p13 : n.rip = base + 55 := by
      change m.rip + 2#64 = _
      rw [p12, BitVec.add_assoc]
      rfl
    refine route_cons (before := n) (after := final) (i := 13) (by decide) running loadedN p13
      (by intro bad; omega) (by intro bad; omega)
      (by intro _; rw [stackN]; exact entry.returnCanonical) ?_ rfl (.done _)
    change (n.rip, _) = _
    rw [p13]
    change (base + 55, [(false, n.regs.rsp, 8)]) = _
    rw [nSP, sp]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
theorem actualRoute (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Route base s s (path s) final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rax = expectedStatus s ∧
      final.mem = expectedMemory s ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none := by
  let a := effect 0 s
  let b := effect 1 a
  let c := effect 2 b
  let d := effect 3 c
  let e := effect 4 d
  have pcFor (off : Val) : s.rip + off = base + off := by rw [entry.pc]
  have compareFlags : e.flags = Flags.sub .q (wanted s) (768 - used s) d.flags := rfl
  have branchTaken : Cc.eval .a e.flags = !fits s := by
    rw [compareFlags, choose_shortage s entry.valid]
  have common {tail : List Nat} {final : Cpu} (r : Route base s (effect 5 e) tail final) :
      Route base s s ([0, 1, 2, 3, 4, 5] ++ tail) final := by
    have pc0 : s.rip = base + 0#64 := by simpa using entry.pc
    refine route_cons (before := s) (after := (a)) (i := 0) (by decide) entry.running entry.loaded pc0
      (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
    change (s.rip, _) = _
    rw [pc0]
    change (base + 0#64, [(false, s.regs.rdi + 0 + 152, 8)]) = _
    simp [eventAt, offsets]
    have pc1 : a.rip = base + 7 := by
      simp only [a, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
    refine route_cons (before := a) (after := (b)) (i := 1) (by decide) entry.running entry.loaded pc1
      (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
    change (a.rip, _) = _
    rw [pc1]
    simp [instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, a, effect, Ea.addr, Ea.offset, Regs.get, eventAt, offsets]
    rfl
    have pc2 : b.rip = base + 10 := by
      simp only [b, a, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
    refine route_cons (before := b) (after := (c)) (i := 2) (by decide) entry.running entry.loaded pc2
      (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
    change (b.rip, _) = _
    rw [pc2]
    rfl
    have pc3 : c.rip = base + 15 := by
      simp only [c, b, a, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
    refine route_cons (before := c) (after := (d)) (i := 3) (by decide) entry.running entry.loaded pc3
      (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
    change (c.rip, _) = _
    rw [pc3]
    rfl
    have pc4 : d.rip = base + 18 := by
      simp only [d, c, b, a, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
    refine route_cons (before := d) (after := (e)) (i := 4) (by decide) entry.running entry.loaded pc4
      (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
    change (d.rip, _) = _
    rw [pc4]
    rfl
    have pc5 : e.rip = base + 21 := by
      simp only [e, d, c, b, a, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
    have capTarget : canonical (e.rip + 2 + 33) = true := by
      rw [pc5, BitVec.add_assoc, BitVec.add_assoc]
      exact entry.capBranchCanonical
    refine route_cons (before := e) (after := (effect 5 e)) (i := 5) (by decide) entry.running entry.loaded pc5
      (fun _ => capTarget) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl r
    change (e.rip, _) = _
    rw [pc5]
    rfl

  cases fit : fits s with
  | false =>
    have taken : effect 5 e = e.setRip (s.rip + 56) := by
      unfold effect branch
      rw [branchTaken, fit]
      simp only [Bool.not_false, if_true, e, d, c, b, a, effect, subtract, compare,
        ripSet, BitVec.add_assoc]
      rfl
    let f := e.setRip (s.rip + 56)
    let g := effect 14 f
    let final := effect 15 g
    have ref := expected_on_shortage s entry.valid fit
    refine ⟨final, ?_, rfl, ?_, ?_, rfl, entry.running⟩
    · simp only [path, fit, Bool.false_eq_true, if_false]
      apply common
      rw [taken]
      have pc14 : f.rip = base + 56 := by
        simp only [f, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
      refine route_cons (before := f) (after := (g)) (i := 14) (by decide) entry.running entry.loaded pc14
        (by intro h; omega) (by intro h; omega) (by rintro (h | h) <;> omega) ?_ rfl ?_
      change (f.rip, _) = _
      rw [pc14]
      rfl
      have pc15 : g.rip = base + 61 := by
        simp only [g, f, effect, ripSet, entry.pc, BitVec.add_assoc, subtract, compare, testFlags] <;> rfl
      refine route_cons (before := g) (after := (final)) (i := 15) (by decide) entry.running entry.loaded pc15
        (by intro h; omega) (by intro h; omega) (fun _ => entry.returnCanonical) ?_ rfl (.done _)
      change (g.rip, _) = _
      rw [pc15]
      rfl

    · rw [ref.1]
      rfl
    · rw [ref.2]
      rfl
  | true =>
    have missed : effect 5 e = e.setRip (s.rip + 23) := by
      unfold effect branch
      rw [branchTaken, fit]
      simp only [Bool.not_true, if_false, e, d, c, b, a, effect, subtract, compare,
        ripSet, BitVec.add_zero, BitVec.add_assoc]
      rfl
    let f := e.setRip (s.rip + 23)
    let g := effect 6 f
    let h := effect 7 g
    let i := effect 8 h
    let updated := s.mem.writeSize .q (s.regs.rdi + 152) (used s + wanted s)
    have hmem : h.mem = updated := by
      change s.mem.writeSize .q (s.regs.rdi + 152) (wanted s + used s) = updated
      rw [BitVec.add_comm (wanted s) (used s)]
    have iMem : i.mem = updated := (readAfterTest h).trans hmem
    have loadedUsed : ImageLoaded base updated :=
      writeLeavesImage entry.loaded (connField_code entry 152 (by decide))
    have stackUsed : updated.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      writeLeavesWord (connField_stack entry 152 (by decide))
    have flagsUsed : flags h = flags s := by
      change h.mem.readSize .q (s.regs.rdi + 8) = _
      rw [hmem]
      apply writeLeavesWord
      intro a ha b hb collision
      change s.regs.rdi + 8 + BitVec.ofNat 64 a =
        s.regs.rdi + 152 + BitVec.ofNat 64 b at collision
      rw [BitVec.add_assoc, BitVec.add_assoc] at collision
      have collision : (8#64 + BitVec.ofNat 64 a) = 152#64 + BitVec.ofNat 64 b := by
        bv_omega
      have nat := congrArg BitVec.toNat collision
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at nat
      omega
    have testTaken : Cc.eval .ne i.flags = transport s := by
      change Cc.eval .ne (Flags.logic .q (flags h &&& 64) h.undefBit.1 h.flags) = _
      rw [flagsUsed]
      simp [Cc.eval, Flags.logic, transport, Flags.fromResult, Value.isZero, Value.trunc_q, bne]
    have successPrefix {tail : List Nat} {final : Cpu}
        (r : Route base s (effect 9 i) tail final) :
        Route base s s ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ tail) final := by
      apply common
      rw [missed]
      have p6 : f.rip = base + 23 := by
        simp only [i, h, g, f, effect, ripSet, entry.pc, BitVec.add_assoc, testFlags] <;> rfl
      refine route_cons (before := f) (after := g) (i := 6) (by decide) entry.running entry.loaded p6
        (by intro bad; omega) (by intro bad; omega)
        (by rintro (bad | bad) <;> omega) ?_ rfl ?_
      change (f.rip, _) = _
      rw [p6]
      rfl
      have p7 : g.rip = base + 26 := by
        simp only [i, h, g, f, effect, ripSet, entry.pc, BitVec.add_assoc, testFlags] <;> rfl
      refine route_cons (before := g) (after := h) (i := 7) (by decide) entry.running entry.loaded p7
        (by intro bad; omega) (by intro bad; omega)
        (by rintro (bad | bad) <;> omega) ?_ rfl ?_
      change (g.rip, _) = _
      rw [p7]
      change (base + 26, [(true, s.regs.rdi + 0 + 152, 8)]) = _
      simp [eventAt, offsets]
      have p8 : h.rip = base + 33 := by
        simp only [i, h, g, f, effect, ripSet, entry.pc, BitVec.add_assoc, testFlags] <;> rfl
      refine route_cons (before := h) (after := i) (i := 8) (by decide) entry.running (show ImageLoaded base h.mem by rw [hmem]; exact loadedUsed) p8
        (by intro bad; omega) (by intro bad; omega)
        (by rintro (bad | bad) <;> omega) ?_ rfl ?_
      change (h.rip, _) = _
      rw [p8]
      change (base + 33, [(false, s.regs.rdi + 0 + 8, 8)]) = _
      simp [eventAt, offsets]
      have p9 : i.rip = base + 41 := by
        simp only [i, h, g, f, effect, ripSet, entry.pc, BitVec.add_assoc, testFlags] <;> rfl
      have target : canonical (i.rip + 2 + 7) = true := by
        rw [p9, BitVec.add_assoc, BitVec.add_assoc]
        exact entry.transportBranchCanonical
      refine route_cons (before := i) (after := (effect 9 i)) (i := 9) (by decide) entry.running (show ImageLoaded base i.mem by rw [iMem]; exact loadedUsed) p9
        (by intro bad; omega) (fun _ => target)
        (by rintro (bad | bad) <;> omega) ?_ rfl r
      change (i.rip, _) = _
      rw [p9]
      rfl
    have ref := expected_on_success s entry.valid fit
    cases mode : transport s with
    | false =>
      have direction : effect 9 i = i.setRip (s.rip + 43) := by
        unfold effect branch
        rw [testTaken, mode]
        simp only [if_false, BitVec.add_zero, i, h, g, f, effect, testFlags, ripSet, BitVec.add_assoc]
        rfl
      let k := i.setRip (s.rip + 43)
      let l := effect 10 k
      let rawUpdated := updated.writeSize .q (s.regs.rdi + 1624) (used s + wanted s)
      have kMem : k.mem = i.mem := rfl
      have kConn : k.regs.rdi = s.regs.rdi := rfl
      have kSum : k.regs.rcx = wanted s + used s := rfl
      have loadedK : ImageLoaded base k.mem := by rw [kMem, iMem]; exact loadedUsed
      have lMem : l.mem = rawUpdated := by
        refine (storeRawMem k).trans ?_
        rw [kMem, kConn, kSum, iMem, BitVec.add_comm (wanted s) (used s)]
      have loadedL : ImageLoaded base l.mem := by
        rw [lMem]
        exact writeLeavesImage loadedUsed (connField_code entry 1624 (by decide))
      have stackL : l.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
        rw [lMem, show rawUpdated.readSize .q s.regs.rsp = updated.readSize .q s.regs.rsp from
          writeLeavesWord (connField_stack entry 1624 (by decide)), stackUsed]
      have kPC : k.rip = base + 43 := by change s.rip + 43#64 = _; exact pcFor 43
      have lPC : l.rip = base + 50 := by
        change k.rip + 7#64 = _
        rw [kPC, BitVec.add_assoc]
        rfl
      let final := effect 13 (effect 12 (effect 11 l))
      obtain ⟨tail, rip, zero, memory, sp, running⟩ :=
        returnTail base s l entry loadedL lPC entry.running rfl rfl rfl stackL
      refine ⟨final, ?_, rip, zero.trans ref.1.symm, ?_, sp, running⟩
      · simp only [path, fit, mode, Bool.false_eq_true, if_true, if_false]
        apply successPrefix
        rw [direction]
        have event : observation k instructions[10] = eventAt base s 10 := by
          change (k.rip, [(true, k.regs.rdi + 0 + 1624, 8)]) = _
          rw [kPC, kConn]
          simp [eventAt, offsets]
        exact route_cons (before := k) (after := l) (i := 10) (by decide) entry.running loadedK kPC
          (by intro bad; omega) (by intro bad; omega) (by rintro (bad | bad) <;> omega) event rfl tail
      · exact memory.trans (by rw [lMem, ref.2, mode]; rfl)
    | true =>
      have direction : effect 9 i = i.setRip (s.rip + 50) := by
        unfold effect branch
        rw [testTaken, mode]
        simp only [if_true, i, h, g, f, effect, testFlags, ripSet, BitVec.add_assoc]
        rfl
      let l := i.setRip (s.rip + 50)
      have lMem : l.mem = updated := iMem
      have loadedL : ImageLoaded base l.mem := by rw [lMem]; exact loadedUsed
      have stackL : l.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by rw [lMem, stackUsed]
      have lPC : l.rip = base + 50 := by change s.rip + 50#64 = _; exact pcFor 50
      let final := effect 13 (effect 12 (effect 11 l))
      obtain ⟨tail, rip, zero, memory, sp, running⟩ :=
        returnTail base s l entry loadedL lPC entry.running rfl rfl rfl stackL
      refine ⟨final, ?_, rip, zero.trans ref.1.symm, ?_, sp, running⟩
      · simp only [path, fit, mode, if_true]
        apply successPrefix
        rw [direction]
        exact tail
      · exact memory.trans (by rw [lMem, ref.2, mode]; rfl)

end Libp2p.NoiseOut.X86_64
