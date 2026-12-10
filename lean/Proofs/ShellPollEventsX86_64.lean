import Requirements.ShellPollEventsX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellPollEventsReference
import Proofs.VarintLengthX86_64
import X86.Theorems

namespace Libp2p.ShellPollEvents.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store return_step zero_reg32)

def replay (layout : Layout) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay layout (step (instructions layout)[i]! s) rest

inductive Ready (layout : Layout) (base input field output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready layout base input field output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets layout).length) (loaded : ImageLoaded layout base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets layout)[i])
      (event : observation s (instructions layout)[i]! = eventAt layout base input field output stack i)
      (ready : Ready layout base input field output stack (step (instructions layout)[i]! s) rest) :
      Ready layout base input field output stack s (i :: rest)

theorem Ready.retires {layout : Layout} {base input field output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready layout base input field output stack s indices) : Runs layout base indices.length s (replay layout s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site layout base s i bound loaded pc) ih

theorem Ready.observed {layout : Layout} {base input field output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready layout base input field output stack s indices) :
    Retires layout base (indices.map (eventAt layout base input field output stack)) s (replay layout s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions layout).length := by cases layout <;> exact bound
    have fetched := fetch_site layout base s i bound loaded pc
    simp only [getElem!_pos (instructions layout) i bound'] at fetched ih ⊢
    exact .next (.exec ⟨i, bound'⟩ running fetched) ih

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

private theorem preserve_code (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) (v : Val) :
    ImageLoaded layout base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded memoryImage
  apply Eq.trans _ entry.loaded
  apply List.map_congr_left
  intro i hi
  have inside : i < (image layout).length := by simpa using hi
  exact congrArg UInt8.ofBitVec (VarintLength.X86_64.writeN_outside s.mem s.regs.rdx
    (base + BitVec.ofNat 64 i) v 8 (entry.codeSeparate i inside))

theorem runs_deterministic {layout : Layout} {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs layout base n s left) (b : Runs layout base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

private theorem stable_return (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact VarintLength.X86_64.writeN_outside _ _ _ _ _ (entry.returnSeparate i hi)

def shifted (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rdi (s.regs.get .rdi <<< (4 : Nat))
           flags := Flags.shiftFlags .shl .q (s.regs.get .rdi) (s.regs.get .rdi <<< (4 : Nat)) 4
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

@[simp] theorem shift_index (s : Cpu) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdi) (.imm8 4), 4⟩ s = shifted s := by
  rw [X86.step_shift_reg_nonzero .shl .q .rdi 4 (by exact running) (by decide)]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
    Regs.get, Regs.set, mask]

@[simp] theorem shift_datum (s : Cpu) (r : GPR) :
    (shifted s).regs.get r = if r = .rdi then s.regs.get .rdi <<< (4 : Nat) else s.regs.get r := by
  cases r <;> rfl

@[simp] theorem shift_rip (s : Cpu) : (shifted s).rip = s.rip + 4 := rfl
@[simp] theorem shift_mem (s : Cpu) : (shifted s).mem = s.mem := rfl
@[simp] theorem shift_running (s : Cpu) : (shifted s).ms = s.ms := rfl

private theorem truncation (v : Val) :
    Value.zext .w v = output (v.setWidth 16) := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat &&& (2 ^ 16 - 1) = ((v.setWidth 16).setWidth 64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

private theorem output_dword (old : Val) (field : BitVec 16) :
    Value.writeView .d old (output field) = output field := by
  apply BitVec.eq_of_toNat_eq
  change (output field).toNat &&& (2 ^ 32 - 1) = (output field).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by have := output_high_zero field; omega)

@[simp] theorem mov_field (s : Cpu) (ea : Ea) (running : s.ms = none) (lock : ea.lock = false) :
    step ⟨.movx .zero .d .w .rax (.mem ea), 5⟩ s =
      Cpu.setRip (s.setReg .q .rax (output ((s.mem.readSize .w (ea.addr s (s.rip + 5))).setWidth 16)))
        (s.rip + 5) := by
  rw [X86.step_movx_memsrc .zero .d .w .rax ea (by exact running) lock]
  simp only [truncation, Cpu.readMem, output_dword]
  rfl

@[simp] private theorem posix_scale (v : Val) : v * 8 = v <<< (3 : Nat) :=
  BitVec.mul_twoPow_eq_shiftLeft v 3

private theorem effective_posix (s : Cpu) (next : Val) :
    ({ base := some .rsi, index := some .rdi, scale := .s8, disp := 6 } : Ea).addr s next =
      s.regs.get .rsi + (s.regs.get .rdi <<< (3 : Nat)) + 6 := by
  simp only [Ea.addr, Ea.offset, Scale.toVal, posix_scale]
  rfl

private theorem effective_windows (s : Cpu) (next : Val) :
    ({ base := some .rsi, index := some .rdi, disp := 10 } : Ea).addr s next =
      s.regs.get .rsi + s.regs.get .rdi + 10 := by
  simp [Ea.addr, Ea.offset, Scale.toVal, BitVec.mul_one, BitVec.add_assoc]

@[simp] private theorem reg_mem (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    (s.setReg sz r v).mem = s.mem := rfl
@[simp] private theorem reg_ms (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    (s.setReg sz r v).ms = s.ms := rfl
@[simp] private theorem shift_after_load (s : Cpu) (v pc : Val) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdi) (.imm8 4), 4⟩ ((s.setReg .q .rdi v).setRip pc) =
      shifted ((s.setReg .q .rdi v).setRip pc) := by
  exact shift_index _ running

@[simp] private theorem rip_mem (s : Cpu) (target : Val) : (s.setRip target).mem = s.mem := rfl
@[simp] private theorem rip_regs (s : Cpu) (target : Val) : (s.setRip target).regs = s.regs := rfl
@[simp] private theorem rip_rip (s : Cpu) (target : Val) : (s.setRip target).rip = target := rfl
@[simp] private theorem flags_regs (s : Cpu) (f : Flags) : (s.setFlags f).regs = s.regs := rfl
@[simp] private theorem flags_mem (s : Cpu) (f : Flags) : (s.setFlags f).mem = s.mem := rfl
@[simp] private theorem undef_regs (s : Cpu) : s.undefBit.2.regs = s.regs := rfl
@[simp] private theorem undef_mem (s : Cpu) : s.undefBit.2.mem = s.mem := rfl
@[simp] private theorem undef_ms (s : Cpu) : s.undefBit.2.ms = s.ms := rfl
@[simp] private theorem regs_zero32 (s : Cpu) (r : GPR) :
    (s.setReg .d .rax 0).regs.get r = if r = .rax then 0 else s.regs.get r := by
  cases r <;> rfl

@[simp] private theorem register_eq (s : Cpu) (r : GPR) : (s.setRip s.rip).regs.get r = s.regs.get r := rfl

set_option linter.unusedSimpArgs false in
theorem ready_path (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) :
    Ready layout base s.regs.rdi (readAddress layout s) s.regs.rdx s.regs.rsp s (path layout) := by
  have pc := entry.pc
  have running := entry.running
  have shiftLoad (v pc : Val) := shift_after_load s v pc running
  have loaded := entry.loaded
  have written := preserve_code layout base s entry
  cases layout <;> unfold path
  all_goals repeat' first | apply Ready.next (by decide) | exact Ready.done _
  all_goals try simp only [instructions, sites,
    List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero, List.getElem!_cons_succ, offsets]
  all_goals simp_all [observation, eventAt, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, effective_posix, effective_windows, Ea.addr, Ea.offset,
    Scale.toVal, posix_scale, BitVec.add_assoc, indexWord, readAddress, address,
    Layout.shift, Layout.reventsOffset, offsets,
    ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
  all_goals try erw [shiftLoad]
  all_goals try simp_all [shiftLoad, posix_scale, BitVec.add_assoc, observation]
  all_goals try rfl
  all_goals try exact posix_scale _

def finalState (layout : Layout) (s : Cpu) : Cpu := replay layout s (path layout)

theorem actual_steps (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) :
    Runs layout base (path layout).length s (finalState layout s) :=
  (ready_path layout base s entry).retires

theorem observed_steps (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) :
    Retires layout base (callTrace layout base s) s (finalState layout s) :=
  (ready_path layout base s entry).observed

def beforeReturn (layout : Layout) (s : Cpu) : Cpu :=
  replay layout s (path layout).dropLast

private theorem replay_append (layout : Layout) (s : Cpu) (p q : List Nat) :
    replay layout s (p ++ q) = replay layout (replay layout s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem before_return (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) :
    let u := beforeReturn layout s
    u.regs.get .rax = 0 ∧ u.mem = referenceMemory layout s ∧ u.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rdi → u.regs.get r = s.regs.get r) ∧
      VarintLength.X86_64.ambient u = VarintLength.X86_64.ambient s ∧ u.oracle.bits = s.oracle.bits := by
  have running := entry.running
  have shiftLoad (v pc : Val) := shift_after_load s v pc running
  cases layout <;> simp_all [beforeReturn, replay, path, instructions, sites,
    referenceMemory, referenceOutput, reference, readAddress, indexWord, address, Layout.shift,
    Layout.reventsOffset, observation, effective_posix, effective_windows, Ea.addr, Ea.offset,
    Scale.toVal, posix_scale, BitVec.add_assoc,
    ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl]
  all_goals try erw [shiftLoad]
  all_goals try simp_all [shiftLoad, effective_posix, effective_windows, Ea.addr, Ea.offset,
    Scale.toVal, BitVec.add_assoc, posix_scale]
  all_goals try rfl
  all_goals simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, shifted, VarintLength.X86_64.ambient, posix_scale,
    BitVec.add_assoc]
  all_goals rw [show ∀ v : Val, Value.writeView .d v 0#64 = 0#64 from fun _ => rfl]
  all_goals simp only [true_and, and_self]
  case posix =>
    constructor
    · have same := posix_scale (s.mem.readSize .q (s.regs.get .rdi))
      erw [same]
    · intro r h₁ h₂
      cases r <;> first | contradiction | rfl
  case windows =>
    intro r h₁ h₂
    cases r <;> first | contradiction | rfl

set_option maxHeartbeats 3000000 in
theorem refinement (layout : Layout) (base : Val) (s : Cpu) (entry : Entry layout base s) :
    let f := finalState layout s
    f.regs.rax = 0#64 ∧ f.mem = referenceMemory layout s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .rsp → f.regs.get r = s.regs.get r) ∧
      VarintLength.X86_64.ambient f = VarintLength.X86_64.ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let u := beforeReturn layout s
  obtain ⟨zero, mem, running, registers, ambient, bits⟩ := before_return layout base s entry
  have stack : u.regs.get .rsp = s.regs.get .rsp := registers .rsp (by decide) (by decide)
  have kept : u.mem.readSize .q (u.regs.get .rsp) = s.mem.readSize .q s.regs.rsp := by
    rw [stack, mem]
    exact stable_return layout base s entry _
  have canonicalRet : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true :=
    kept ▸ entry.returnCanonical
  have tail : finalState layout s = step ⟨.ret, 1⟩ u := by
    have ends : path layout = (path layout).dropLast ++ [(path layout).length - 1] := by
      cases layout <;> rfl
    unfold finalState
    conv => lhs; rw [ends]
    rw [replay_append]
    cases layout <;> rfl
  rw [tail, return_step u running canonicalRet]
  refine ⟨?_, mem, kept, ?_, running, ?_, ambient, bits⟩
  · change (u.setReg .q .rsp (u.regs.get .rsp + 8)).regs.get .rax = _
    rw [get_quad, if_neg (by decide)]
    exact zero
  · change (u.setReg .q .rsp (u.regs.get .rsp + 8)).regs.get .rsp = s.regs.get .rsp + 8
    rw [get_quad, if_pos rfl, stack]
  · intro r notA notI notS
    change (u.setReg .q .rsp (u.regs.get .rsp + 8)).regs.get r = s.regs.get r
    rw [get_quad, if_neg notS]
    exact registers r notA notI

end Libp2p.ShellPollEvents.X86_64
