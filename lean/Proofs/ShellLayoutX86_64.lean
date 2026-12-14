import Requirements.ShellLayoutX86_64
import Proofs.ShellLayoutX86_64Steps
import Proofs.ShellLayoutReference
import Proofs.VarintLengthX86_64

namespace Libp2p.ShellLayout.X86_64

open X86

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step instructions[i]! s) rest

inductive Ready (base input output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base input output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < offsets.length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offsets[i])
      (event : observation s instructions[i]! = eventAt base input output stack i)
      (ready : Ready base input output stack (step instructions[i]! s) rest) :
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
    have bound' : i < instructions.length := bound
    have fetched := fetch_site base s i bound loaded pc
    simp only [getElem!_pos instructions i bound'] at fetched ih ⊢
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

@[simp] private theorem cmp_mem (s : Cpu) (r : GPR) (v : Val) (w : Nat) :
    (compare s r v w).mem = s.mem := rfl
@[simp] private theorem cmp_ms (s : Cpu) (r : GPR) (v : Val) (w : Nat) :
    (compare s r v w).ms = s.ms := rfl
@[simp] private theorem cmp_regs (s : Cpu) (r : GPR) (v : Val) (w : Nat) :
    (compare s r v w).regs = s.regs := rfl
@[simp] private theorem cmp_rip (s : Cpu) (r : GPR) (v : Val) (w : Nat) :
    (compare s r v w).rip = s.rip + BitVec.ofNat 64 w := rfl

@[simp] private theorem test_mem (s : Cpu) (r : GPR) (w : Nat) :
    (testZero s r w).mem = s.mem := rfl
@[simp] private theorem test_ms (s : Cpu) (r : GPR) (w : Nat) :
    (testZero s r w).ms = s.ms := rfl
@[simp] private theorem test_regs (s : Cpu) (r : GPR) (w : Nat) :
    (testZero s r w).regs = s.regs := rfl
@[simp] private theorem test_rip (s : Cpu) (r : GPR) (w : Nat) :
    (testZero s r w).rip = s.rip + BitVec.ofNat 64 w := rfl

@[simp] private theorem multi_mem (s : Cpu) (r : GPR) (a b : Val) (w : Nat) :
    (multiplied s r a b w).mem = s.mem := rfl
@[simp] private theorem multi_ms (s : Cpu) (r : GPR) (a b : Val) (w : Nat) :
    (multiplied s r a b w).ms = s.ms := rfl
@[simp] private theorem multi_regs (s : Cpu) (r : GPR) (a b : Val) (w : Nat) :
    (multiplied s r a b w).regs = (s.setReg .q r (a * b)).regs := rfl
@[simp] private theorem multi_rip (s : Cpu) (r : GPR) (a b : Val) (w : Nat) :
    (multiplied s r a b w).rip = s.rip + BitVec.ofNat 64 w := rfl

theorem field_inside {base a : Val} (h : Field base a) (i : Nat) (hi : i < 8) :
    ∃ j < 48, a + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨i,by omega,rfl⟩
  · exact ⟨8+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨16+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨24+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨32+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨40+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem field_outside (m : Mem) {base a : Val} (h : Field base a) (v addr : Val)
    (away : ∀ j < 48, addr ≠ base + BitVec.ofNat 64 j) :
    (m.writeSize .q a v).read addr = m.read addr := by
  apply VarintLength.X86_64.writeN_outside
  intro i hi
  obtain ⟨j,hj,eq⟩ := field_inside h i hi
  rw [eq]
  exact away j hj

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s)
    {a : Val} (h : Field (s.regs.get .rsi) a) (m : Mem) (v : Val) (loaded : ImageLoaded base m) :
    ImageLoaded base (m.writeSize .q a v) := by
  unfold ImageLoaded memoryImage
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (field_outside m h v _ (entry.codeSeparate i (List.mem_range.mp hi)))

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s)
    {a : Val} (h : Field (s.regs.get .rsi) a) (m : Mem) (v : Val) :
    (m.writeSize .q a v).readSize .q (s.regs.get .rsp) = m.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  exact fun i hi => field_outside m h v _ (entry.returnSeparate i hi)

private theorem if_lt_swap {α : Type} (a b : Nat) (yes no : α) :
    (if a < b then yes else no) = (if b ≤ a then no else yes) := by
  by_cases h : a < b
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

@[simp] private theorem get_dword (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .d dst v).regs.get src =
      if src = dst then v &&& 0xffffffff#64 else s.regs.get src := by
  cases dst <;> cases src <;> simp [Cpu.setReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
/-- This proof uses complete linked instruction encodings at every reached fetch. -/
theorem ready_path (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rsp) s (path (params s)) := by
  have pc := entry.pc
  have running := entry.running
  have loaded := entry.loaded
  have failure := entry.failureTarget
  have wr0 := preserve_code base s entry (a := s.regs.get .rsi) (by simp [Field])
  have wr1 := preserve_code base s entry (a := s.regs.get .rsi + 8#64) (by simp [Field])
  have wr2 := preserve_code base s entry (a := s.regs.get .rsi + 16#64) (by simp [Field])
  have wr3 := preserve_code base s entry (a := s.regs.get .rsi + 24#64) (by simp [Field])
  have wr4 := preserve_code base s entry (a := s.regs.get .rsi + 32#64) (by simp [Field])
  have wr5 := preserve_code base s entry (a := s.regs.get .rsi + 40#64) (by simp [Field])
  unfold path
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals repeat' first | apply Ready.next (by decide) | exact Ready.done _
  all_goals try simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd,
    List.getElem!_cons_zero, List.getElem!_cons_succ, offsets]
  all_goals simp_all (config := { maxSteps := 200000 }) [params, BitVec.add_assoc, if_lt_swap,
    observation, eventAt, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, offsets, ← show ∀ registers : Regs, registers.get .rsp = registers.rsp from fun _ => rfl]
  all_goals repeat' first | (with_reducible apply wr5) | (with_reducible apply wr4) | (with_reducible apply wr3) | (with_reducible apply wr2) | (with_reducible apply wr1) | (with_reducible apply wr0) | (with_reducible exact loaded)

def finalState (s : Cpu) : Cpu := replay s (path (params s))

theorem actual_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base (path (params s)).length s (finalState s) :=
  (ready_path base s entry).retires

theorem observed_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (finalState s) :=
  (ready_path base s entry).observed

theorem path_bounded (p : Params) : (path p).length ≤ 28 := by
  unfold path
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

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

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
/-- Return value, exact memory effect and core return address on all parameter words. -/
theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let final := finalState s
    final.regs.rax = (reference (params s)).status ∧
    final.mem = referenceMemory s ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none := by
  have pc := entry.pc
  have running := entry.running
  have failure := entry.failureTarget
  have ret := entry.returnCanonical
  have retStable0 := preserve_return base s entry (a := s.regs.get .rsi) (by simp [Field])
  have retStable1 := preserve_return base s entry (a := s.regs.get .rsi + 8#64) (by simp [Field])
  have retStable2 := preserve_return base s entry (a := s.regs.get .rsi + 16#64) (by simp [Field])
  have retStable3 := preserve_return base s entry (a := s.regs.get .rsi + 24#64) (by simp [Field])
  have retStable4 := preserve_return base s entry (a := s.regs.get .rsi + 32#64) (by simp [Field])
  have retStable5 := preserve_return base s entry (a := s.regs.get .rsi + 40#64) (by simp [Field])
  change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true at ret
  change (finalState s).regs.get .rax = _ ∧ _ ∧
    (finalState s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    (finalState s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧ _
  unfold finalState path referenceMemory reference
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals simp_all [replay, instructions, sites, BitVec.add_assoc, if_lt_swap,
    valid_iff, ShellSize.Result.status, get_dword, Value.trunc, Size.mask, params, writeLayout, rounded, stride, entriesOffset, pollOffset]
  all_goals try (with_reducible rfl)
  have h : valid (params s) := by
    simp only [valid_iff, params]
    exact ⟨by assumption, by omega, by omega, by omega⟩
  have eq := packedSize_eq _ h
  simp only [packedSize,params] at eq
  rw [← eq]
  simp only [Regs.get, BitVec.add_comm, BitVec.add_assoc,
    BitVec.mul_comm, BitVec.mul_assoc]

end Libp2p.ShellLayout.X86_64
