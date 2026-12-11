import Requirements.GsReadyX86_64
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Reference.GsReady

namespace Libp2p.GsReady.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store mov_reg return_step zero_reg32 condition_below)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base input output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base input output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets).length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i])
      (event : observation s (instructions)[i]! = eventAt base input output stack i)
      (ready : Ready base input output stack (step (instructions)[i]! s) rest) :
      Ready base input output stack s (i :: rest)

theorem Ready.retires {base input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input output stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input output stack s indices) :
    Retires base (indices.map (eventAt base input output stack)) s (replay s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions).length := bound
    have fetched := fetch_site base s i bound loaded pc
    simp only [getElem!_pos (instructions) i bound'] at fetched ih ⊢
    exact .next (.exec ⟨i, bound'⟩ running fetched) ih

set_option linter.unnecessarySimpa false in
@[simp] private theorem get_quad (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .q dst v).regs.get src = if src = dst then v else s.regs.get src := by
  by_cases h : src = dst
  · subst src
    simpa [Cpu.getReg] using
      Cpu.getReg_setReg_same s .q dst v
  · simpa [Cpu.getReg, h] using
      Cpu.getReg_setReg_ne s .q .q dst src v (Ne.symm h)

@[simp] private theorem setRip_ms (s : Cpu) (target : Val) : (s.setRip target).ms = s.ms := rfl
@[simp] private theorem setFlags_ms (s : Cpu) (f : Flags) : (s.setFlags f).ms = s.ms := rfl

theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

def zeroState (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def stateCompare (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .d (Value.trunc .d (s.mem.readSize .d (s.regs.rdi + 4))) 1 s.flags)).setRip (s.rip + 4)

def flagTest (s : Cpu) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (peerFlags s &&& 2) s.undefBit.1 s.flags)).setRip (s.rip + 8)

def streamCompare (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q (peerStream s) (-1) s.flags)).setRip (s.rip + 5)

private theorem dword_read (m : Mem) (p : Val) :
    Value.trunc .d (m.readSize .d p) = m.readSize .d p := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have mask : (4294967295 : Val).getLsbD bit = decide (bit < 32) := by
    have cases : ∀ k : Fin 64, (4294967295 : Val).getLsbD k.val = decide (k.val < 32) := by decide +kernel
    exact cases ⟨bit, bound⟩
  simp only [Value.trunc, Mem.readSize, Mem.readN, Size.bytes, Size.mask,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, Nat.sub_sub]
  rw [mask]
  by_cases small : bit < 32
  · simp [small]
  · simp (disch := omega) [small, show ¬bit < 8 by omega, show ¬bit - 8 < 8 by omega,
      show ¬bit - 16 < 8 by omega, show ¬bit - 24 < 8 by omega]

set_option linter.unusedSimpArgs false in
theorem compare_state (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stateCompare s := by
  change step ⟨.bin .cmp .d (.mem {base := some .rdi, disp := 4}) (.imm 1), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Regs.get, stateCompare, dword_read, show Value.trunc .d 1#64 = 1#64 from rfl]

set_option linter.unusedSimpArgs false in
theorem test_flags (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = flagTest s := by
  change step ⟨.bin .test .q (.mem {base := some .rdi, disp := 72}) (.imm 2), 8⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Regs.get, flagTest, peerFlags]

set_option linter.unusedSimpArgs false in
theorem compare_stream (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = streamCompare s := by
  change step ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 80}) (.imm (-1)), 5⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Regs.get, streamCompare, peerStream]

set_option linter.unusedSimpArgs false in
theorem set_boolean (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s =
      (s.setReg .b .rax (if s.flags.zf then 0 else 1)).setRip (s.rip + 3) := by
  change step ⟨.setcc .ne (.reg .rax), 3⟩ s = _
  cases flag : s.flags.zf <;> simp [step, Cpu.stopped, running, Op.lockIllegal,
    Cpu.writeOperand, Cc.eval, flag]

theorem state_z (s : Cpu) : (stateCompare s).flags.zf = (peerState s == 1) := by
  let a := s.setReg .q .rax (s.mem.readSize .d (s.regs.rdi + 4))
  exact ShellAddress.X86_64.cc32 a .rax 1 4

theorem flags_z (s : Cpu) : (flagTest s).flags.zf = !(peerFlags s).getLsbD 1 := by
  have zz (word : Val) (af : Bool) (f : Flags) :
      (Flags.logic .q word af f).zf = (word == 0) := by
    simp [Flags.logic, Flags.fromResult, Value.isZero]
  rw [show (flagTest s).flags.zf = (Flags.logic .q (peerFlags s &&& 2) s.undefBit.1 s.flags).zf from rfl,
    zz]
  change ((peerFlags s &&& 2#64) == 0#64) = _
  rw [flags_mask]
  cases (peerFlags s).getLsbD 1 <;> rfl

theorem stream_z (s : Cpu) : (streamCompare s).flags.zf = (peerStream s == (-1 : Val)) := by
  change (Flags.sub .q (peerStream s) (-1) s.flags).zf = _
  simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add]
  change peerStream s = 0#64 + -1 ↔ peerStream s = -1
  rw [BitVec.zero_add]

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (referenceMemory s) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [referenceMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.outputOwned ⟨j, jInside⟩).1 ⟨⟨i, inside⟩, hit.symm⟩

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s) :
    (referenceMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [referenceMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.outputOwned ⟨j, jInside⟩).2.2 ⟨⟨i, inside⟩, hit.symm⟩

def finalState (s : Cpu) : Cpu := replay s (path s)

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 5000000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rsp s (path s) ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let a := zeroState s
  let b := stateCompare a
  let c := b.setRip (base + 8)
  let d := flagTest c
  let e := d.setRip (base + 18)
  let f := streamCompare e
  let g := (f.setReg .q .rax (result s)).setRip (base + 26)
  have live := entry.running
  have sPC := entry.pc
  have aPC : a.rip = base + 2 := by
    change s.rip + 2 = _
    rw [sPC]
  have bPC : b.rip = base + 6 := by
    change a.rip + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = base + 16 := by
    change base + 8 + 8 = base + 16
    rw [BitVec.add_assoc]
    rfl
  have fPC : f.rip = base + 23 := by
    change base + 18 + 5 = base + 23
    rw [BitVec.add_assoc]
    rfl
  have h0 : step instructions[0]! s = a := zero_reg32 s .rax 2 live
  have h1 : step instructions[1]! a = b := compare_state a live
  have h2 : step instructions[2]! b =
      if peerState s = 1 then c else b.setRip (base + 26) := by
    rw [show instructions[2]! = ⟨.jcc .ne 18, 2⟩ from rfl,
      Libp2p.ShellSize.X86_64.conditional_branch b .ne 18 2 live]
    have test : b.flags.zf = (peerState s == 1) := state_z a
    simp only [Cc.eval, test, bPC, BitVec.add_assoc]
    by_cases holds : peerState s = 1
    · have yn : (peerState s == 1) = true := beq_iff_eq.mpr holds
      rw [yn, if_pos holds]
      rfl
    · have yn : (peerState s == 1) = false := Bool.eq_false_iff.mpr (fun yes => holds (beq_iff_eq.mp yes))
      rw [yn, if_neg holds]
      change b.setRipChecked (base + 26) = _
      exact Libp2p.ShellSize.X86_64.checked_branch _ _ entry.branchCanonical
  have h3 : step instructions[3]! c = d := test_flags c live
  have h4 : step instructions[4]! d =
      if (peerFlags s).getLsbD 1 then e else d.setRip (base + 26) := by
    rw [show instructions[4]! = ⟨.jcc .e 8, 2⟩ from rfl,
      Libp2p.ShellSize.X86_64.conditional_branch d .e 8 2 live]
    have test : d.flags.zf = !(peerFlags s).getLsbD 1 := flags_z c
    simp only [Cc.eval, test, dPC, BitVec.add_assoc]
    cases (peerFlags s).getLsbD 1
    · change d.setRipChecked (base + 26) = d.setRip (base + 26)
      exact Libp2p.ShellSize.X86_64.checked_branch _ _ entry.branchCanonical
    · rfl
  have h5 : step instructions[5]! e = f := compare_stream e live
  have h6 (state : peerState s = 1) (flag : (peerFlags s).getLsbD 1 = true) :
      step instructions[6]! f = g := by
    rw [set_boolean f live]
    have test : f.flags.zf = (peerStream s == (-1 : Val)) := stream_z e
    rw [test]
    have pc : f.rip + 3 = base + 26 := by rw [fPC, BitVec.add_assoc]; rfl
    rw [pc]
    change _ = (f.setReg .q .rax (result s)).setRip (base + 26)
    have full (a : Val) (small : a = 0 ∨ a = 1) :
        f.setReg .b .rax a = f.setReg .q .rax a := by
      have old : f.regs.rax = 0 := rfl
      rcases small with rfl | rfl <;>
        simp [Cpu.setReg, Regs.set, Regs.get, Value.writeView, old] <;> rfl
    by_cases stream : peerStream s = (-1 : Val)
    · have yes : (peerStream s == (-1 : Val)) = true := beq_iff_eq.mpr stream
      rw [yes, show result s = 0 from if_neg (fun ready => ready.2.2 stream), if_pos rfl, full _ (.inl rfl)]
    · have no : (peerStream s == (-1 : Val)) = false := Bool.eq_false_iff.mpr (fun yes => stream (beq_iff_eq.mp yes))
      rw [no, show result s = 1 from if_pos ⟨state, flag, stream⟩, if_neg Bool.noConfusion, full _ (.inr rfl)]
  have loaded := preserve_code base s entry
  by_cases state : peerState s = 1
  · by_cases flag : (peerFlags s).getLsbD 1 = true
    · have gateA : step instructions[2]! b = c := by simpa only [state, if_true] using h2
      have gateB : step instructions[4]! d = e := by simpa only [flag, if_true] using h4
      let pre := g
      have value : pre.regs.rax = result s := rfl
      have prePC : pre.rip = base + 26 := rfl
      let post := ({pre with mem := referenceMemory s}).setRip (base + 29)
      let clean := zeroState post
      have cleanPC : clean.rip = base + 31 := by
        change base + 29 + 2 = base + 31
        rw [BitVec.add_assoc]
        rfl
      have h7 : step instructions[7]! pre = post := by
        change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩ pre = _
        rw [mov_store pre .rax .rsi 0 3 live]
        change ({pre with mem := pre.mem.writeSize .q (pre.regs.rsi + 0#64) pre.regs.rax} : Cpu).setRip (pre.rip + 3) = _
        rw [value, BitVec.add_zero, prePC, BitVec.add_assoc]
        rfl
      have h8 : step instructions[8]! post = clean := zero_reg32 post .rax 2 live
      have stack : clean.mem.readSize .q clean.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
      have h9 : step instructions[9]! clean =
          (clean.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
        change step ⟨.ret, 1⟩ clean = _
        rw [return_step clean live (by rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
        rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]
        rfl
      have sitesEq : path s = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
        unfold path accessClass readClass
        rw [if_neg (fun no => no state), if_pos flag] <;> rfl
      constructor
      · rw [sitesEq]
        refine .next (i := 0) (by decide) entry.loaded live (by change s.rip = base + 0#64; rw [sPC, BitVec.add_zero]) ?_ ?_
        · unfold observation eventAt
          rw [sPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h0]
        refine .next (i := 1) (by decide) entry.loaded live (by simpa using (aPC)) ?_ ?_
        · unfold observation eventAt
          rw [aPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h1]
        refine .next (i := 2) (by decide) entry.loaded live (by simpa using (bPC)) ?_ ?_
        · unfold observation eventAt
          rw [bPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [gateA]
        refine .next (i := 3) (by decide) entry.loaded live (by simpa using (show c.rip = base + 8 from rfl)) ?_ ?_
        · unfold observation eventAt
          rw [show c.rip = base + 8 from rfl]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h3]
        refine .next (i := 4) (by decide) entry.loaded live (by simpa using (dPC)) ?_ ?_
        · unfold observation eventAt
          rw [dPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [gateB]
        refine .next (i := 5) (by decide) entry.loaded live (by simpa using (show e.rip = base + 18 from rfl)) ?_ ?_
        · unfold observation eventAt
          rw [show e.rip = base + 18 from rfl]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h5]
        refine .next (i := 6) (by decide) entry.loaded live (by simpa using (fPC)) ?_ ?_
        · unfold observation eventAt
          rw [fPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h6 state flag]
        refine .next (i := 7) (by decide) entry.loaded live (show pre.rip = base + 26 from prePC) ?_ ?_
        · unfold observation eventAt
          rw [prePC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h7]
        refine .next (i := 8) (by decide) loaded live (by simpa using (show post.rip = base + 29 from rfl)) ?_ ?_
        · unfold observation eventAt
          rw [show post.rip = base + 29 from rfl]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h8]
        refine .next (i := 9) (by decide) loaded live (by simpa using (cleanPC)) ?_ (.done _)
        · unfold observation eventAt
          rw [cleanPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      · unfold finalState
        rw [sitesEq]
        dsimp only [replay]
        rw [h0, h1, gateA, h3, gateB, h5, h6 state flag, h7, h8, h9]
        refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
        intro r keep
        cases r <;> first | rfl | simp at keep
    · have z : result s = 0 := if_neg (fun pass => flag pass.2.1)
      have gateA : step instructions[2]! b = c := by simpa only [state, if_true] using h2
      have gateB : step instructions[4]! d = d.setRip (base + 26) := by simpa only [flag, if_false] using h4
      let pre := d.setRip (base + 26)
      have value : pre.regs.rax = result s := z.symm
      have prePC : pre.rip = base + 26 := rfl
      let post := ({pre with mem := referenceMemory s}).setRip (base + 29)
      let clean := zeroState post
      have cleanPC : clean.rip = base + 31 := by
        change base + 29 + 2 = base + 31
        rw [BitVec.add_assoc]
        rfl
      have h7 : step instructions[7]! pre = post := by
        change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩ pre = _
        rw [mov_store pre .rax .rsi 0 3 live]
        change ({pre with mem := pre.mem.writeSize .q (pre.regs.rsi + 0#64) pre.regs.rax} : Cpu).setRip (pre.rip + 3) = _
        rw [value, BitVec.add_zero, prePC, BitVec.add_assoc]
        rfl
      have h8 : step instructions[8]! post = clean := zero_reg32 post .rax 2 live
      have stack : clean.mem.readSize .q clean.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
      have h9 : step instructions[9]! clean =
          (clean.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
        change step ⟨.ret, 1⟩ clean = _
        rw [return_step clean live (by rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
        rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]
        rfl
      have sitesEq : path s = [0, 1, 2, 3, 4, 7, 8, 9] := by
        unfold path accessClass readClass
        rw [if_neg (fun no => no state), if_neg flag] <;> rfl
      constructor
      · rw [sitesEq]
        refine .next (i := 0) (by decide) entry.loaded live (by change s.rip = base + 0#64; rw [sPC, BitVec.add_zero]) ?_ ?_
        · unfold observation eventAt
          rw [sPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h0]
        refine .next (i := 1) (by decide) entry.loaded live (by simpa using (aPC)) ?_ ?_
        · unfold observation eventAt
          rw [aPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h1]
        refine .next (i := 2) (by decide) entry.loaded live (by simpa using (bPC)) ?_ ?_
        · unfold observation eventAt
          rw [bPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [gateA]
        refine .next (i := 3) (by decide) entry.loaded live (by simpa using (show c.rip = base + 8 from rfl)) ?_ ?_
        · unfold observation eventAt
          rw [show c.rip = base + 8 from rfl]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h3]
        refine .next (i := 4) (by decide) entry.loaded live (by simpa using (dPC)) ?_ ?_
        · unfold observation eventAt
          rw [dPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [gateB]
        refine .next (i := 7) (by decide) entry.loaded live (show pre.rip = base + 26 from prePC) ?_ ?_
        · unfold observation eventAt
          rw [prePC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h7]
        refine .next (i := 8) (by decide) loaded live (by simpa using (show post.rip = base + 29 from rfl)) ?_ ?_
        · unfold observation eventAt
          rw [show post.rip = base + 29 from rfl]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
        rw [h8]
        refine .next (i := 9) (by decide) loaded live (by simpa using (cleanPC)) ?_ (.done _)
        · unfold observation eventAt
          rw [cleanPC]
          simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
            YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      · unfold finalState
        rw [sitesEq]
        dsimp only [replay]
        rw [h0, h1, gateA, h3, gateB, h7, h8, h9]
        refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
        intro r keep
        cases r <;> first | rfl | simp at keep
  · have z : result s = 0 := if_neg (fun pass => state pass.1)
    have gateA : step instructions[2]! b = b.setRip (base + 26) := by simpa only [state, if_false] using h2
    let pre := b.setRip (base + 26)
    have value : pre.regs.rax = result s := z.symm
    have prePC : pre.rip = base + 26 := rfl
    let post := ({pre with mem := referenceMemory s}).setRip (base + 29)
    let clean := zeroState post
    have cleanPC : clean.rip = base + 31 := by
      change base + 29 + 2 = base + 31
      rw [BitVec.add_assoc]
      rfl
    have h7 : step instructions[7]! pre = post := by
      change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩ pre = _
      rw [mov_store pre .rax .rsi 0 3 live]
      change ({pre with mem := pre.mem.writeSize .q (pre.regs.rsi + 0#64) pre.regs.rax} : Cpu).setRip (pre.rip + 3) = _
      rw [value, BitVec.add_zero, prePC, BitVec.add_assoc]
      rfl
    have h8 : step instructions[8]! post = clean := zero_reg32 post .rax 2 live
    have stack : clean.mem.readSize .q clean.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
    have h9 : step instructions[9]! clean =
        (clean.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
      change step ⟨.ret, 1⟩ clean = _
      rw [return_step clean live (by rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
      rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]
      rfl
    have sitesEq : path s = [0, 1, 2, 7, 8, 9] := by
      unfold path accessClass readClass
      rw [if_pos state] <;> rfl
    constructor
    · rw [sitesEq]
      refine .next (i := 0) (by decide) entry.loaded live (by change s.rip = base + 0#64; rw [sPC, BitVec.add_zero]) ?_ ?_
      · unfold observation eventAt
        rw [sPC]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      rw [h0]
      refine .next (i := 1) (by decide) entry.loaded live (by simpa using (aPC)) ?_ ?_
      · unfold observation eventAt
        rw [aPC]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      rw [h1]
      refine .next (i := 2) (by decide) entry.loaded live (by simpa using (bPC)) ?_ ?_
      · unfold observation eventAt
        rw [bPC]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      rw [gateA]
      refine .next (i := 7) (by decide) entry.loaded live (show pre.rip = base + 26 from prePC) ?_ ?_
      · unfold observation eventAt
        rw [prePC]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      rw [h7]
      refine .next (i := 8) (by decide) loaded live (by simpa using (show post.rip = base + 29 from rfl)) ?_ ?_
      · unfold observation eventAt
        rw [show post.rip = base + 29 from rfl]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
      rw [h8]
      refine .next (i := 9) (by decide) loaded live (by simpa using (cleanPC)) ?_ (.done _)
      · unfold observation eventAt
        rw [cleanPC]
        simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    · unfold finalState
      rw [sitesEq]
      dsimp only [replay]
      rw [h0, h1, gateA, h7, h8, h9]
      refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
      intro r keep
      cases r <;> first | rfl | simp at keep

theorem observed_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (finalState s) :=
  (execution base s entry).1.observed

theorem actual_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base (path s).length s (finalState s) :=
  (execution base s entry).1.retires

theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.GsReady.X86_64
