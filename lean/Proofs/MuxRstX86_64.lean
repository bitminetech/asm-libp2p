import Proofs.MuxRstX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.MuxRst.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem observeAt {base : Val} {initial s t : Cpu} {count : Word} (i : Fin 9)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (validReturn : i.val = 8 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (event : observation s instructions[i.val] = eventAt base initial count i.val)
    (transition : effect i s = t) :
    ObservedStep base s t (eventAt base initial count i.val) := by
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

private theorem no_alias {s : Cpu}
    {p n : Nat} (inside : p + n ≤ queueBytes)
    {other : Val} {k : Nat} (span : SpanApart s.regs.rdi queueBytes other k)
    (i : Fin k) (j : Fin n) :
    other + BitVec.ofNat 64 i.val ≠ stateAddr s p + BitVec.ofNat 64 j.val := by
  simpa only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc] using
    (span ⟨p + j.val, by omega⟩ i).symm

private theorem image_write {base : Val} {s : Cpu} {count : Word} {reset : ResetWord} {m : Mem}
    (entry : Entry base s count reset) (loaded : ImageLoaded base m)
    {p n : Nat} (inside : p + n ≤ queueBytes) (value : Val) :
    ImageLoaded base (m.writeN (stateAddr s p) value n) := by
  apply image_transport loaded
  intro i bound
  apply writeN_outside
  intro j hj
  exact no_alias (s := s) inside entry.codeSeparate ⟨i, bound⟩ ⟨j, hj⟩

private theorem stack_write {base : Val} {s : Cpu} {count : Word} {reset : ResetWord} (entry : Entry base s count reset)
    (m : Mem) {offset n : Nat} (fits : offset + n ≤ queueBytes) (value : Val) :
    (m.writeN (stateAddr s offset) value n).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro k hk
  exact no_alias (s := s) fits entry.stackSeparate ⟨j, hj⟩ ⟨k, hk⟩

private theorem slot_address (addr count : Addr) :
    addr + count * 4 + 8 = addr + BitVec.ofNat 64 (slotOffset count) := by
  change addr + count * 4#64 + 8#64 = addr + BitVec.ofNat 64 (8 + 4 * count.toNat)
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  rw [BitVec.mul_comm (4#64), BitVec.add_assoc, BitVec.add_comm (8#64)]
  rfl

theorem executes (base : Val) (s : Cpu) (count : Word) (reset : ResetWord)
    (entry : Entry base s count reset) :
    ∃ final, Retires base (callTrace base s count) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s count reset ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .rdx, .rsi, .rsp] : List GPR) → final.regs.get r = s.regs.get r) := by
  let a0 := s
  let a1 := (a0.setReg .q .rdx count).setRip (a0.rip + 3)
  let a2 := effect 1 a1
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 7#64 := by
    change a1.rip + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have loadCount : effect 0 a0 = a1 := by
    have loaded := entry.countWord
    change s.mem.readSize .q (s.regs.rdi + 0#64) = count at loaded
    rw [BitVec.add_zero] at loaded
    change (a0.setReg .q .rdx (s.mem.readSize .q s.regs.rdi)).setRip (a0.rip + 3) = _
    rw [loaded]
  have branchFlag : Cc.eval .ae a2.flags = !hasRoom count := by
    change (!Cc.eval .b (Flags.sub .q count 6 a1.flags)) = _
    rw [Libp2p.ShellSize.X86_64.condition_below]
    rfl
  have o0 := observeAt 0 (initial := s) (count := count) (s := a0) (t := a1)
    entry.loaded entry.running pc0 (by intro h; contradiction) (by rw [show a0 = s from rfl]; simp [observation, eventAt, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, stateAddr, entry.pc, offsets]) loadCount
  have o1 := observeAt 1 (initial := s) (count := count) (s := a1) (t := a2)
    entry.loaded entry.running pc1 (by intro h; contradiction) (by
      change (a1.rip, []) = (base + 3#64, [])
      rw [pc1]) rfl
  by_cases room : hasRoom count = true
  · let a3 := a2.setRip (a2.rip + 2)
    let a4 := (a3.setReg .d .rsi (reset.setWidth 64)).setRip (a3.rip + 2)
    let a5 := ({a4 with mem := s.mem.writeSize .d (slotAddr s count) (reset.setWidth 64)} : Cpu).setRip (a4.rip + 4)
    let a6 := effect 5 a5
    let a7 := ({a6 with mem := a6.mem.writeSize .q (stateAddr s 0) (count + 1)} : Cpu).setRip (a6.rip + 3)
    let a8 := effect 7 a7
    let a9 := (a8.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have branch : effect 2 a2 = a3 := by
      change (if Cc.eval .ae a2.flags then _ else _) = _
      rw [branchFlag, room]
      rfl
    have resetLoad : effect 3 a3 = a4 := by
      have loaded := entry.resetWord
      change s.mem.readSize .d (s.regs.rsi + 0#64) = reset.setWidth 64 at loaded
      rw [BitVec.add_zero] at loaded
      change (a3.setReg .d .rsi (s.mem.readSize .d s.regs.rsi)).setRip (a3.rip + 2) = _
      rw [loaded]
    have operand : slotOperand a4 = slotAddr s count := slot_address _ _
    have rsi : a4.regs.rsi = reset.setWidth 64 := by
      change Value.trunc .d (reset.setWidth 64) = _
      exact truncate_reset reset
    have slotStore : effect 4 a4 = a5 := by
      change ({a4 with mem := s.mem.writeSize .d (slotOperand a4) (Value.trunc .d a4.regs.rsi)} : Cpu).setRip (a4.rip + 4) = _
      rw [operand, rsi, truncate_reset]
    have countStore : effect 6 a6 = a7 := by
      change ({a6 with mem := a6.mem.writeSize .q s.regs.rdi (count + 1)} : Cpu).setRip (a6.rip + 3) = _
      simp [a7, stateAddr]
    have imageSlot : ImageLoaded base a5.mem :=
      image_write entry entry.loaded (slot_fits room).2 _
    have imageCount : ImageLoaded base a7.mem :=
      image_write entry imageSlot (p := 0) (by decide : 0 + 8 ≤ queueBytes) _
    have stackSlot : a5.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      stack_write entry s.mem (slot_fits room).2 _
    have stackCount : a7.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      (stack_write entry a5.mem (offset := 0) (by decide : 0 + 8 ≤ queueBytes) _).trans stackSlot
    have returnStep : effect 8 a8 = a9 := by
      change (a8.setReg .q .rsp (s.regs.rsp + 8)).setRip (a7.mem.readSize .q s.regs.rsp) = _
      rw [stackCount]
    have pc3 : a3.rip = base + 9#64 := by
      change a2.rip + 2#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    have pc4 : a4.rip = base + 11#64 := by
      change a3.rip + 2#64 = _
      rw [pc3, BitVec.add_assoc]
      rfl
    have pc5 : a5.rip = base + 15#64 := by
      change a4.rip + 4#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have pc6 : a6.rip = base + 18#64 := by
      change a5.rip + 3#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have pc7 : a7.rip = base + 21#64 := by
      change a6.rip + 3#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have pc8 : a8.rip = base + 23#64 := by
      change a7.rip + 2#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o2 := observeAt 2 (initial := s) (count := count) (s := a2) (t := a3)
      entry.loaded entry.running pc2 (by intro h; contradiction) (by
        change (a2.rip, _) = (base + 7#64, _)
        rw [pc2]
        rfl) branch
    have o3 := observeAt 3 (initial := s) (count := count) (s := a3) (t := a4)
      entry.loaded entry.running pc3 (by intro h; contradiction) (by
        change (a3.rip, _) = (base + 9#64, _)
        rw [pc3]
        change (_, [(false, s.regs.rsi + 0#64 + 0#64, 4)]) = (_, [(false, s.regs.rsi + 0#64, 4)])
        rw [BitVec.add_zero]) resetLoad
    have o4 := observeAt 4 (initial := s) (count := count) (s := a4) (t := a5)
      entry.loaded entry.running pc4 (by intro h; contradiction) (by
        change (a4.rip, [(true, slotOperand a4, 4)]) =
          (base + 11#64, [(true, slotAddr s count, 4)])
        rw [pc4, operand]) slotStore
    have o5 := observeAt 5 (initial := s) (count := count) (s := a5) (t := a6)
      imageSlot entry.running pc5 (by intro h; contradiction) (by
        change (a5.rip, _) = (base + 15#64, _)
        rw [pc5]
        rfl) rfl
    have o6 := observeAt 6 (initial := s) (count := count) (s := a6) (t := a7)
      imageSlot entry.running pc6 (by intro h; contradiction) (by
        change (a6.rip, _) = (base + 18#64, _)
        rw [pc6]
        change (_, [(true, s.regs.rdi + 0#64 + 0#64, 8)]) = (_, [(true, s.regs.rdi + 0#64, 8)])
        rw [BitVec.add_zero]) countStore
    have o7 := observeAt 7 (initial := s) (count := count) (s := a7) (t := a8)
      imageCount entry.running pc7 (by intro h; contradiction) (by
        change (a7.rip, _) = (base + 21#64, _)
        rw [pc7]
        rfl) rfl
    have o8 := observeAt 8 (initial := s) (count := count) (s := a8) (t := a9)
      imageCount entry.running pc8 (by
        intro _
        change canonical (a7.mem.readSize .q s.regs.rsp) = true
        rw [stackCount]
        exact entry.returnCanonical) (by
        change (a8.rip, _) = (base + 23#64, _)
        rw [pc8]
        rfl) returnStep
    have trace : Retires base (callTrace base s count) s a9 := by
      unfold callTrace path
      rw [if_pos room]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5
        (.next o6 (.next o7 (.next o8 (.done _)))))))))
    refine ⟨a9, trace, rfl, rfl, rfl, entry.running, ?_, rfl, rfl, ?_⟩
    · rw [referenceMemory, if_pos room, nextCount, if_pos room]
      rfl
    · intro reg keep
      cases reg <;> first | rfl | simp at keep
  · let a7 := a2.setRip (base + 21)
    let a8 := effect 7 a7
    let a9 := effect 8 a8
    have skipPc : a2.rip + 2#64 + 12#64 = base + 21#64 := by
      rw [pc2, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have branch : effect 2 a2 = a7 := by
      have full : hasRoom count = false := Bool.eq_false_iff.mpr room
      change (if Cc.eval .ae a2.flags then _ else _) = _
      rw [branchFlag, full]
      change a2.setRipChecked (a2.rip + 2#64 + 12#64) = _
      rw [skipPc, Libp2p.ShellSize.X86_64.checked_branch _ _ entry.skipCanonical]
      rfl
    have pc7 : a7.rip = base + 21#64 := rfl
    have pc8 : a8.rip = base + 23#64 := by
      change a7.rip + 2#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have o2 := observeAt 2 (initial := s) (count := count) (s := a2) (t := a7)
      entry.loaded entry.running pc2 (by intro h; contradiction) (by
        change (a2.rip, _) = (base + 7#64, _)
        rw [pc2]
        rfl) branch
    have o7 := observeAt 7 (initial := s) (count := count) (s := a7) (t := a8)
      entry.loaded entry.running pc7 (by intro h; contradiction) (by
        change (a7.rip, _) = (base + 21#64, _)
        rw [pc7]
        rfl) rfl
    have o8 := observeAt 8 (initial := s) (count := count) (s := a8) (t := a9)
      entry.loaded entry.running pc8 (by intro _; exact entry.returnCanonical) (by
        change (a8.rip, _) = (base + 23#64, _)
        rw [pc8]
        rfl) rfl
    have trace : Retires base (callTrace base s count) s a9 := by
      unfold callTrace path
      rw [if_neg room]
      exact .next o0 (.next o1 (.next o2 (.next o7 (.next o8 (.done _)))))
    refine ⟨a9, trace, rfl, rfl, rfl, entry.running, ?_, rfl, rfl, ?_⟩
    · rw [referenceMemory, if_neg room]
      rfl
    · intro reg keep
      cases reg <;> first | rfl | simp at keep

end Libp2p.MuxRst.X86_64
