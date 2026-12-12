import Proofs.QConnBindX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QConnBind.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem observeAt {base : Val} {initial s t : Cpu} {b : Binding} (i : Fin 14)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (validReturn : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true)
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

private theorem no_alias {s : Cpu} {b : Binding}
    {p n : Nat} (inside : p + n ≤ b.extent)
    {other : Val} {k : Nat} (span : SpanApart s.regs.rdi b.extent other k)
    (i : Fin k) (j : Fin n) :
    other + BitVec.ofNat 64 i.val ≠ stateAddr s p + BitVec.ofNat 64 j.val := by
  simpa only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc] using
    (span ⟨p + j.val, by omega⟩ i).symm

private theorem image_write {base : Val} {s : Cpu} {b : Binding} {m : Mem}
    (entry : Entry base s b) (loaded : ImageLoaded base m)
    {p n : Nat} (inside : p + n ≤ b.extent) (value : Val) :
    ImageLoaded base (m.writeN (stateAddr s p) value n) := by
  apply image_transport loaded
  intro i bound
  apply writeN_outside
  intro j hj
  exact no_alias (s := s) (b := b) inside entry.codeSeparate ⟨i, bound⟩ ⟨j, hj⟩

private theorem stack_write {base : Val} {s : Cpu} {b : Binding} (entry : Entry base s b)
    (m : Mem) {offset n : Nat} (fits : offset + n ≤ b.extent) (value : Val) :
    (m.writeN (stateAddr s offset) value n).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro k hk
  exact no_alias (s := s) (b := b) fits entry.stackSeparate ⟨j, hj⟩ ⟨k, hk⟩

private theorem afterHandleRead (s : Cpu) (b : Binding) {offset : Nat} (header : offset + 8 ≤ 2008) :
    (s.mem.writeSize .q (handleAddr s b) b.handle).readSize .q (stateAddr s offset) =
      s.mem.readSize .q (stateAddr s offset) := by
  have beginTable := b.layout.connections.startAfterHeader
  have handleEnd := (handle_fits b.layout b.inTable).1
  have last := b.layout.mapFits
  have extent := b.extent_fits
  apply may_readN
  intro j hj
  apply writeN_outside
  intro k hk
  change k < 8 at hk
  change j < 8 at hj
  intro eq
  unfold handleAddr stateAddr at eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have wordsEqual := congrArg (fun v : Val => v - s.regs.rdi) eq
  change (_ - s.regs.rdi) = (_ - s.regs.rdi) at wordsEqual
  rw [BitVec.add_comm s.regs.rdi, BitVec.add_sub_cancel,
    BitVec.add_comm s.regs.rdi, BitVec.add_sub_cancel] at wordsEqual
  have nats := congrArg BitVec.toNat wordsEqual
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show handleOffset b.geometry b.index + k < 2^64 by omega)] at nats
  unfold handleOffset at nats
  omega

private theorem branchTarget (base : Val) (s : Cpu) (b : Binding)
    (pc : s.rip = base + 24#64)
    (previous : Flags)
    (flags : s.flags = Flags.sub .q (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count) previous)
    (canonicalSkip : canonical (base + 56#64) = true) :
    effect 5 s = s.setRip (if b.key < b.geometry.count then base + 26#64 else base + 56#64) := by
  change (if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2#64 + 30#64) else s.setRip (s.rip + 2#64)) = _
  have bool (f : Flags) : Cc.eval .ae (Flags.sub .q (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count) f) =
      !decide (b.key < b.geometry.count) := by
    change (!Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count) f)) = _
    rw [Libp2p.ShellSize.X86_64.condition_below]
    simp only [b.compareKey]
  rw [show Cc.eval .ae s.flags = !decide (b.key < b.geometry.count) from (congrArg (Cc.eval .ae) flags).trans (bool _)]
  have advance : s.rip + 2#64 = base + 26#64 := by rw [pc, BitVec.add_assoc]; rfl
  have skip : s.rip + 2#64 + 30#64 = base + 56#64 := by rw [advance, BitVec.add_assoc]; rfl
  rw [skip, advance, Libp2p.ShellSize.X86_64.checked_branch _ _ canonicalSkip]
  by_cases within : b.key < b.geometry.count <;> simp [within]

private theorem truncate_zeroExtend (v : BitVec 32) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  rw [lowWord_trunc, lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

/-- Executes the current image with the ordered data and stack observations. -/
theorem executes (base : Val) (s : Cpu) (b : Binding) (entry : Entry base s b) :
    ∃ final, Retires base (callTrace base s b) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s b ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR) → final.regs.get r = s.regs.get r) := by
  let hm := s.mem.writeSize .q (handleAddr s b) b.handle
  let a0 := s
  let a1 := (a0.setReg .q .rcx b.handle).setRip (a0.rip + 3#64)
  let a2 := (a1.setReg .q .rax (BitVec.ofNat 64 b.slot)).setRip (a1.rip + 4#64)
  let a3 := ({a2 with mem := hm} : Cpu).setRip (a2.rip + 8#64)
  let a4 := (a3.setReg .q .rcx (BitVec.ofNat 64 b.key)).setRip (a3.rip + 2#64)
  let a5 := (a4.setFlags (Flags.sub .q (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count) a4.flags)).setRip (a4.rip + 7#64)
  have handleFit : handleOffset b.geometry b.index + 8 ≤ b.extent := by
    have h := (handle_fits b.layout b.inTable).1
    have m := b.layout.mapFits
    omega
  have imageH : ImageLoaded base hm := image_write entry entry.loaded handleFit b.handle
  have stackH : hm.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    stack_write entry s.mem handleFit b.handle
  have step0 : effect 0 a0 = a1 := by
    change (a0.setReg .q .rcx (s.mem.readSize .q s.regs.rsi)).setRip (a0.rip + 3#64) = _
    have word := entry.handleWord
    change s.mem.readSize .q (s.regs.rsi + 0#64) = b.handle at word
    rw [BitVec.add_zero] at word
    rw [word]
  have step1 : effect 1 a1 = a2 := by
    change (a1.setReg .q .rax (s.mem.readSize .q (inputAddr s slotField))).setRip (a1.rip + 4#64) = _
    rw [entry.slotWord]
  have step2 : effect 2 a2 = a3 := by
    change ({a2 with mem := a2.mem.writeSize .q (s.regs.rdi + BitVec.ofNat 64 b.slot + 1664#64) b.handle} : Cpu).setRip (a2.rip + 8#64) = _
    rw [b.handleAddress]
    rfl
  have step3 : effect 3 a3 = a4 := by
    change (a3.setReg .d .rcx (Value.trunc .d b.handle)).setRip (a3.rip + 2#64) = _
    rw [lowWord_trunc, lowWord, b.keyWord]
    have word : Value.trunc .d (BitVec.ofNat 64 b.key) = BitVec.ofNat 64 b.key := by
      rw [← b.keyWord, truncate_zeroExtend]
    simp [a4, Cpu.setReg, Value.writeView, word]
  have step4 : effect 4 a4 = a5 := by
    change (a4.setFlags (Flags.sub .q (BitVec.ofNat 64 b.key) (hm.readSize .q (stateAddr s Conn.stateCountField)) a4.flags)).setRip (a4.rip + 7#64) = _
    rw [afterHandleRead s b (by decide), entry.countWord]
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 7#64 := by
    change a1.rip + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 15#64 := by
    change a2.rip + 8#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 17#64 := by
    change a3.rip + 2#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 24#64 := by
    change a4.rip + 7#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (b := b) (s := a0) (t := a1)
    (by exact entry.loaded) (by exact entry.running) pc0
    (by intro h; contradiction) (by
      change (a0.rip, _) = (base + 0#64, _)
      rw [pc0]
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, inputAddr, handleField, Regs.get, eventAt, offsets, a0]
    ) step0
  have o1 := observeAt 1 (initial := s) (b := b) (s := a1) (t := a2)
    (by exact entry.loaded) (by exact entry.running) pc1
    (by intro h; contradiction) (by
      change (a1.rip, _) = (base + 3#64, _)
      rw [pc1]
      change (_, [(false, s.regs.rsi + 0#64 + 8#64, 8)]) =
        (_, [(false, inputAddr s slotField, 8)])
      rw [BitVec.add_zero]
      rfl
    ) step1
  have o2 := observeAt 2 (initial := s) (b := b) (s := a2) (t := a3)
    (by exact entry.loaded) (by exact entry.running) pc2
    (by intro h; contradiction) (by
      change (a2.rip, _) = (base + 7#64, _)
      rw [pc2]
      change (_, [(true, s.regs.rdi + BitVec.ofNat 64 b.slot * 1#64 + 1664#64, 8)]) = _; rw [BitVec.mul_one, b.handleAddress]; rfl
    ) step2
  have o3 := observeAt 3 (initial := s) (b := b) (s := a3) (t := a4)
    (by exact imageH) (by exact entry.running) pc3
    (by intro h; contradiction) (by
      change (a3.rip, _) = (base + 15#64, _)
      rw [pc3]
      rfl
    ) step3
  have o4 := observeAt 4 (initial := s) (b := b) (s := a4) (t := a5)
    (by exact imageH) (by exact entry.running) pc4
    (by intro h; contradiction) (by
      change (a4.rip, _) = (base + 17#64, _)
      rw [pc4]
      change (_, [(false, s.regs.rdi + 0#64 + 1304#64, 8)]) =
        (_, [(false, stateAddr s Conn.stateCountField, 8)])
      rw [BitVec.add_zero]
      rfl
    ) step4
  by_cases within : b.key < b.geometry.count
  · let a6 := a5.setRip (base + 26#64)
    let a7 := ((a6.setFlags (Flags.sub .q (BitVec.ofNat 64 b.slot) (BitVec.ofNat 64 b.geometry.start) a6.flags)).setReg .q .rax
      (BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start)).setRip (a6.rip + 7#64)
    let a8 := shifted a7
    let a9 := multiplied a8
    let a10 := (a9.setReg .q .rdx (BitVec.ofNat 64 b.map)).setRip (a9.rip + 7#64)
    let a11 := effect 10 a10
    let mm := hm.writeSize .d (mapAddr s b) ((BitVec.ofNat 32 b.index).setWidth 64)
    let a12 := ({a11 with mem := mm} : Cpu).setRip (a11.rip + 3#64)
    let a13 := effect 12 a12
    let a14 := (a13.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have step5 : effect 5 a5 = a6 := by
      rw [branchTarget base a5 b pc5 a4.flags rfl entry.skipCanonical, if_pos within]
    have step6 : effect 6 a6 = a7 := by
      let w := hm.readSize .q (stateAddr s Conn.stateStartField)
      change ((a6.setFlags (Flags.sub .q (BitVec.ofNat 64 b.slot) w a6.flags)).setReg .q .rax
        (BitVec.ofNat 64 b.slot - w)).setRip (a6.rip + 7#64) = _
      have hw : w = BitVec.ofNat 64 b.geometry.start := by
        change (s.mem.writeSize .q (handleAddr s b) b.handle).readSize .q (stateAddr s Conn.stateStartField) =
          BitVec.ofNat 64 b.geometry.start
        rw [afterHandleRead s b (by decide), entry.startWord]
      rw [hw]
    have step7 : effect 7 a7 = a8 := rfl
    have step8 : effect 8 a8 = a9 := rfl
    have indexWord : a9.regs.rax = (BitVec.ofNat 32 b.index).setWidth 64 := by
      rw [show a9.regs.rax = (multiplied a8).regs.rax from rfl, multiplied_value]
      change (quotientWord (BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start)).setWidth 64 = _
      rw [b.slotIndexWord]
    have step9 : effect 9 a9 = a10 := by
      change (a9.setReg .q .rdx (hm.readSize .q (stateAddr s mapField))).setRip (a9.rip + 7#64) = _
      rw [afterHandleRead s b (by decide), entry.mapWord]
    have step10 : effect 10 a10 = a11 := rfl
    have mapEA : mapOperand a11 = mapAddr s b := by
      change BitVec.ofNat 64 b.map + s.regs.rdi + BitVec.ofNat 64 b.key * 4#64 = _
      rw [BitVec.add_comm (BitVec.ofNat 64 b.map), b.mapAddress]
      rfl
    have step11 : effect 11 a11 = a12 := by
      change ({a11 with mem := hm.writeSize .d (mapOperand a11) (Value.trunc .d a11.regs.rax)} : Cpu).setRip (a11.rip + 3#64) = _
      rw [mapEA, show a11.regs.rax = a9.regs.rax from rfl, indexWord, truncate_zeroExtend]
    have step12 : effect 12 a12 = a13 := rfl
    have stackM : mm.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      (stack_write entry hm (map_fits b.layout within).1 _).trans stackH
    have step13 : effect 13 a13 = a14 := by
      change (a13.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (mm.readSize .q s.regs.rsp) = _
      rw [stackM]
      rfl
    have imageM : ImageLoaded base mm := image_write entry imageH (map_fits b.layout within).1 _
    have pc6 : a6.rip = base + 26#64 := rfl
    have pc7 : a7.rip = base + 33#64 := by
      change a6.rip + 7#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have pc8 : a8.rip = base + 37#64 := by
      change a7.rip + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have pc9 : a9.rip = base + 43#64 := by
      change a8.rip + 6#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have pc10 : a10.rip = base + 50#64 := by
      change a9.rip + 7#64 = _
      rw [pc9, BitVec.add_assoc]
      rfl
    have pc11 : a11.rip = base + 53#64 := by
      change a10.rip + 3#64 = _
      rw [pc10, BitVec.add_assoc]
      rfl
    have pc12 : a12.rip = base + 56#64 := by
      change a11.rip + 3#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    have pc13 : a13.rip = base + 58#64 := by
      change a12.rip + 2#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (b := b) (s := a5) (t := a6)
      (by exact imageH) (by exact entry.running) pc5
      (by intro h; contradiction) (by
        change (a5.rip, _) = (base + 24#64, _)
        rw [pc5]
        rfl
      ) step5
    have o6 := observeAt 6 (initial := s) (b := b) (s := a6) (t := a7)
      (by exact imageH) (by exact entry.running) pc6
      (by intro h; contradiction) (by
        change (a6.rip, _) = (base + 26#64, _)
        rw [pc6]
        change (_, [(false, s.regs.rdi + 0#64 + 1296#64, 8)]) =
          (_, [(false, stateAddr s Conn.stateStartField, 8)])
        rw [BitVec.add_zero]
        rfl
      ) step6
    have o7 := observeAt 7 (initial := s) (b := b) (s := a7) (t := a8)
      (by exact imageH) (by exact entry.running) pc7
      (by intro h; contradiction) (by
        change (a7.rip, _) = (base + 33#64, _)
        rw [pc7]
        rfl
      ) step7
    have o8 := observeAt 8 (initial := s) (b := b) (s := a8) (t := a9)
      (by exact imageH) (by exact entry.running) pc8
      (by intro h; contradiction) (by
        change (a8.rip, _) = (base + 37#64, _)
        rw [pc8]
        rfl
      ) step8
    have o9 := observeAt 9 (initial := s) (b := b) (s := a9) (t := a10)
      (by exact imageH) (by exact entry.running) pc9
      (by intro h; contradiction) (by
        change (a9.rip, _) = (base + 43#64, _)
        rw [pc9]
        change (_, [(false, s.regs.rdi + 0#64 + 1496#64, 8)]) =
          (_, [(false, stateAddr s mapField, 8)])
        rw [BitVec.add_zero]
        rfl
      ) step9
    have o10 := observeAt 10 (initial := s) (b := b) (s := a10) (t := a11)
      (by exact imageH) (by exact entry.running) pc10
      (by intro h; contradiction) (by
        change (a10.rip, _) = (base + 50#64, _)
        rw [pc10]
        rfl
      ) step10
    have o11 := observeAt 11 (initial := s) (b := b) (s := a11) (t := a12)
      (by exact imageH) (by exact entry.running) pc11
      (by intro h; contradiction) (by
        change (a11.rip, _) = (base + 53#64, _)
        rw [pc11]
        change (_, [(true, a11.regs.rdx + a11.regs.rcx * Scale.s4.toVal + 0#64, 4)]) = _
        rw [BitVec.add_zero, show Scale.s4.toVal = 4#64 from rfl]
        change (_, [(true, mapOperand a11, 4)]) = _
        rw [mapEA]
      ) step11
    have o12 := observeAt 12 (initial := s) (b := b) (s := a12) (t := a13)
      (by exact imageM) (by exact entry.running) pc12
      (by intro h; contradiction) (by
        change (a12.rip, _) = (base + 56#64, _)
        rw [pc12]
        rfl
      ) step12
    have o13 := observeAt 13 (initial := s) (b := b) (s := a13) (t := a14)
      (by exact imageM) (by exact entry.running) pc13
      (by intro _; change canonical (mm.readSize .q s.regs.rsp) = true; rw [stackM]; exact entry.returnCanonical) (by
        change (a13.rip, _) = (base + 58#64, _)
        rw [pc13]
        rfl
      ) step13
    refine ⟨a14, ?_, rfl, rfl, rfl, entry.running, ?_, rfl, rfl, ?_⟩
    · have pathEq : path b = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
        simp only [path, Binding.writesMap, within, decide_true, if_true]
        rfl
      rw [callTrace, pathEq]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.done a14))))))))))))))
    · change mm = referenceMemory s b
      simp [mm, hm, referenceMemory, mapUpdate, mapAddr, show handleSlot b.handle < b.geometry.count from within]
    · intro r kept
      cases r <;> try solve | simp at kept
      all_goals rfl
  · let a12 := a5.setRip (base + 56#64)
    let a13 := effect 12 a12
    let a14 := (a13.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have step5 : effect 5 a5 = a12 := by
      rw [branchTarget base a5 b pc5 a4.flags rfl entry.skipCanonical, if_neg within]
    have step12 : effect 12 a12 = a13 := rfl
    have step13 : effect 13 a13 = a14 := by
      change (a13.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (hm.readSize .q s.regs.rsp) = _
      rw [stackH]
      rfl
    have pc12 : a12.rip = base + 56#64 := rfl
    have pc13 : a13.rip = base + 58#64 := by
      change a12.rip + 2#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    have o5 := observeAt 5 (initial := s) (b := b) (s := a5) (t := a12)
      (by exact imageH) (by exact entry.running) pc5
      (by intro h; contradiction) (by
        change (a5.rip, _) = (base + 24#64, _)
        rw [pc5]
        rfl
      ) step5
    have o12 := observeAt 12 (initial := s) (b := b) (s := a12) (t := a13)
      (by exact imageH) (by exact entry.running) pc12
      (by intro h; contradiction) (by
        change (a12.rip, _) = (base + 56#64, _)
        rw [pc12]
        rfl
      ) step12
    have o13 := observeAt 13 (initial := s) (b := b) (s := a13) (t := a14)
      (by exact imageH) (by exact entry.running) pc13
      (by intro _; change canonical (hm.readSize .q s.regs.rsp) = true; rw [stackH]; exact entry.returnCanonical) (by
        change (a13.rip, _) = (base + 58#64, _)
        rw [pc13]
        rfl
      ) step13
    refine ⟨a14, ?_, rfl, rfl, rfl, entry.running, ?_, rfl, rfl, ?_⟩
    · have pathEq : path b = [0, 1, 2, 3, 4, 5, 12, 13] := by
        simp only [path, Binding.writesMap, within, decide_false, Bool.false_eq_true, if_false]
        rfl
      rw [callTrace, pathEq]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o12 (.next o13 (.done a14))))))))
    · change hm = referenceMemory s b
      simp [hm, hm, referenceMemory, mapUpdate, mapAddr, show ¬ handleSlot b.handle < b.geometry.count from within]
    · intro r kept
      cases r <;> try solve | simp at kept
      all_goals rfl

end Libp2p.QConnBind.X86_64
