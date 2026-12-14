import Proofs.FanoutClearTopicX86_64Write

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (subspan)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def incremented (base : Val) (u : Cpu) : Cpu :=
  ((u.setFlags (Flags.inc .q u.regs.r12 u.flags)).setReg .q .r12 (u.regs.r12 + 1#64)).setRip
    (site base 29)

def backedge (base : Val) (u : Cpu) : Cpu := (incremented base u).setRip (site base 10)

theorem nextRow {base : Val} {s u : Cpu} (e : Entry base s)
    (image : HasImage base u.mem) (live : u.ms = none) (pc : u.rip = site base 28) (n : Nat) :
    Retires base [access base s n 28, access base s n 29] u (backedge base u) := by
  let v := incremented base u
  have inc := wrapperStep 28 image live pc
  change Step base u (step instructions[28]! u) (u.rip, []) at inc
  have ie : step instructions[28]! u = v := by
    change step ⟨.un .inc .q (.reg .r12), 3⟩ u = _
    have next : u.rip + 3#64 = site base 29 := by
      rw [pc]
      change base + 105#64 + 3#64 = base + 108#64
      rw [BitVec.add_assoc]
      rfl
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.get, Flags.addResult, Value.trunc, Size.mask, (show ∀ w : Val, w &&& 18446744073709551615#64 = w from fun _ => BitVec.and_allOnes), v, incremented, next]
  rw [ie, pc] at inc
  have jmp := wrapperStep (s := v) 29 image live rfl
  change Step base v (step instructions[29]! v) (v.rip, []) at jmp
  have je : step instructions[29]! v = backedge base u := by
    change step ⟨.jmp (.rel (-84)), 2⟩ v = _
    have target : v.rip + 2#64 + 18446744073709551532#64 = site base 10 := by
      change base + 108#64 + 2#64 + (-84#64) = base + 26#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    simp [step, Cpu.stopped, Op.lockIllegal, show v.ms = none from live, target,
      Cpu.setRipChecked, Cpu.setRip, show canonical (site base 10) = true from e.wrapperCanonical 26, backedge]
    simp [v, show (incremented base u).ms = none from live]
  rw [je] at jmp
  exact .next inc (.next jmp (.done _))

theorem oneIteration {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (valid : n < (input s).peers) :
    ∃ v, Retires base (iteration base s n) t v ∧ Header base s v (n+1) := by
  obtain ⟨u, nested, r⟩ := returnFromLeaf e h valid
  obtain ⟨row, rowRegs, _, _⟩ := rowRead e h r valid
  obtain ⟨test, testRegs, testMem, testLive⟩ := testMember e h r valid
  let earlier := (Retires.next (compareCount e h) (.next (branchByCount e h) (.done _))).append
    ((setupLeaf e h valid).append (nested.append (row.append test)))
  let m := if member ((input s).flags n) then
    (u.mem.writeSize .q ((input s).flagsAddress n) (clear ((input s).flags n))).writeSize .q
      (input s).countAddress (BitVec.ofNat 64 ((input s).remaining (n+1)))
    else u.mem
  have memEq : VarintLength.X86_64.ReadEq m (activeMemory base s (n+1)) := by
    simpa only [m, r.memory] using memoryAfterBody e h valid
  have finish (w : Cpu) (wr : w.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx w.regs.rcx)
      (wm : w.mem = m) (wp : w.rip = site base 28) (wl : w.ms = none)
      (wi : HasImage base w.mem) :
      Retires base [access base s n 28,access base s n 29] w (backedge base w) ∧
      Header base s (backedge base w) (n+1) := by
    have wsp : w.regs.rsp = slot s 1 := (congrArg Regs.rsp wr).trans r.stack
    have wst : w.regs.rbx = (input s).state := (congrArg Regs.rbx wr).trans r.state
    have waddr : w.regs.rbp = address (input s).state (input s).topicOffset :=
      (congrArg Regs.rbp wr).trans r.topicAddr
    have wn : w.regs.r12 = BitVec.ofNat 64 n := (congrArg Regs.r12 wr).trans r.index
    have wt : w.regs.r13 = BitVec.ofNat 64 (input s).topic := (congrArg Regs.r13 wr).trans r.topic
    refine ⟨nextRow e wi wl wp n, ⟨by omega, rfl, wl, wsp, wst, waddr, ?_, wt, ?_⟩⟩
    · change w.regs.r12 + 1#64 = _
      rw [wn, BitVec.ofNat_add]
    · change VarintLength.X86_64.ReadEq w.mem _
      rwa [wm]
  cases hit : member ((input s).flags n)
  · let w := chosen base s u n
    have regs := testRegs.trans rowRegs
    have wr : w.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx w.regs.rcx := by
      calc
        _ = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx ((input s).flags n) := regs
        _ = _ := congrArg _ (congrArg Regs.rcx regs).symm
    obtain ⟨run, ret⟩ := finish w wr (by simpa only [m, hit, Bool.false_eq_true, if_false] using testMem)
      (by simp [w, chosen, hit, Cpu.setRip]) testLive (testMem ▸ returnedImage e h r)
    refine ⟨backedge base w, ?_, ret⟩
    simpa [iteration, hit, List.append_assoc, List.range_succ] using earlier.append run
  · let w := countStored base s u n
    obtain ⟨stores, live, regs⟩ := clearMarked e h r valid hit
    have wr : w.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx w.regs.rcx := by
      calc
        _ = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx (BitVec.ofNat 64 ((input s).remaining (n+1))) := regs
        _ = _ := congrArg _ (congrArg Regs.rcx regs).symm
    have first := storeImage e (returnedImage e h r) ((input s).flagsAddress n) (clear ((input s).flags n))
      (fun _ => subspan (flagsFits e.geometry valid))
    have wi : HasImage base w.mem := storeImage e first _ _ (fun _ => subspan (countFits e.geometry))
    obtain ⟨run, ret⟩ := finish w wr (by simp [w, m, hit, countStored, flagsStored]) rfl live wi
    refine ⟨backedge base w, ?_, ret⟩
    simpa [iteration, hit, List.append_assoc, List.range_succ] using earlier.append (stores.append run)

theorem scanPrefix {base : Val} {s t : Cpu} (e : Entry base s) (start : Header base s t 0)
    (n : Nat) (bound : n ≤ (input s).peers) :
    ∃ u, Retires base ((List.range n).flatMap (iteration base s)) t u ∧ Header base s u n := by
  induction n with
  | zero => exact ⟨t, .done _, start⟩
  | succ n ih =>
    obtain ⟨u, segment, h⟩ := ih (by omega)
    obtain ⟨v, step, after⟩ := oneIteration e h (by omega)
    refine ⟨v, ?_, after⟩
    rw [List.range_succ, List.flatMap_append]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using segment.append step

end Libp2p.FanoutClearTopic.X86_64
