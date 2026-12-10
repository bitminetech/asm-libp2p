import Requirements.ShellEntryX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellEntryReference
import Proofs.VarintLengthX86_64

namespace Libp2p.ShellEntry.X86_64

open X86
open Libp2p.ShellSize.X86_64 (compare testZero multiplied)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step instructions[i]! s) rest

inductive Ready (base context input output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base context input output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < offsets.length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offsets[i])
      (event : observation s instructions[i]! = eventAt base context input output stack i)
      (ready : Ready base context input output stack (step instructions[i]! s) rest) :
      Ready base context input output stack s (i :: rest)

theorem Ready.retires {base context input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base context input output stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base context input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base context input output stack s indices) :
    Retires base (indices.map (eventAt base context input output stack)) s (replay s indices) := by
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

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded memoryImage
  apply Eq.trans _ entry.loaded
  apply List.map_congr_left
  intro i hi
  have inside : i < image.length := by simpa using hi
  exact congrArg UInt8.ofBitVec (VarintLength.X86_64.writeN_outside s.mem s.regs.rdx
    (base + BitVec.ofNat 64 i) v 8 (entry.codeSeparate i inside))

@[simp] private theorem get_dword (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .d dst v).regs.get src =
      if src = dst then v &&& 0xffffffff#64 else s.regs.get src := by
  cases dst <;> cases src <;> simp [Cpu.setReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

@[simp] private theorem mov_reg32 (s : Cpu) (dst src : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.mov .d (.reg dst) (.reg src), width⟩ s =
      (s.setReg .d dst (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Value.trunc, Size.mask]
  cases dst <;> simp [Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask, BitVec.and_assoc]

@[simp] private theorem compare_reg (s : Cpu) (dst src : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg dst) (.reg src), width⟩ s = compare s dst (s.regs.get src) width := by
  simp [step, ShellSize.X86_64.compare, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

@[simp] private theorem condition_above_equal (f : Flags) (a b : Val) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 15000000 in
theorem ready_path (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp s (path s) := by
  have pc := entry.pc
  have running := entry.running
  have loaded := entry.loaded
  have absent := entry.absentTarget
  have written := preserve_code base s entry
  change ∀ v, ImageLoaded base (s.mem.writeSize .q (s.regs.get .rdx) v) at written
  unfold path
  split
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals repeat' first | apply Ready.next (by decide) | exact Ready.done _
  all_goals try simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd,
    List.getElem!_cons_zero, List.getElem!_cons_succ, offsets]
  all_goals simp_all (config := { maxSteps := 200000 }) [params, handle, BitVec.add_assoc, masked_nat,
    observation, eventAt, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, offsets, Nat.le_of_not_gt, ← show ∀ r : Regs, r.get .rdi = r.rdi from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rsi = r.rsi from fun _ => rfl, ← show ∀ r : Regs, r.get .rdx = r.rdx from fun _ => rfl,
    ← show ∀ r : Regs, r.get .rsp = r.rsp from fun _ => rfl]
  all_goals try rfl
  all_goals (try rename_i present)
  all_goals try simp only [if_neg (Nat.not_le.mpr present)]
  all_goals try simp_all [BitVec.add_assoc, observation, eventAt, offsets]


def finalState (s : Cpu) : Cpu := replay s (path s)

theorem actual_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base (path s).length s (finalState s) :=
  (ready_path base s entry).retires

theorem observed_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (finalState s) :=
  (ready_path base s entry).observed

theorem path_bounded (s : Cpu) : (path s).length ≤ 13 := by
  unfold path
  split <;> decide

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

private theorem stable_return (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact VarintLength.X86_64.writeN_outside _ _ _ _ _ (entry.returnSeparate i hi)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let f := finalState s
    f.regs.rax = 0#64 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none := by
  have pc := entry.pc
  have running := entry.running
  have absent := entry.absentTarget
  have ret := entry.returnCanonical
  have retStable := stable_return base s entry
  change ∀ v, (s.mem.writeSize .q (s.regs.get .rdx) v).readSize .q (s.regs.get .rsp) =
    s.mem.readSize .q (s.regs.get .rsp) at retStable
  change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true at ret
  have strideStored := entry.strideStored
  have entriesStored := entry.entriesStored
  change s.mem.readSize .q (s.regs.get .rdi + 24#64) = _ at strideStored
  change s.mem.readSize .q (s.regs.get .rdi + 88#64) = _ at entriesStored
  change (finalState s).regs.get .rax = _ ∧ _ ∧
    (finalState s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    (finalState s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧ _
  unfold finalState path
  split <;> rename_i present
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals simp_all [replay, instructions, sites, params, handle, BitVec.add_assoc, masked_nat, Nat.le_of_not_gt]
  · have concrete : index (s.mem.readSize .q (s.regs.get .rsi)) <
        (s.mem.readSize .q (s.regs.get .rdi + 8#64)).toNat := present
    simp only [if_neg (Nat.not_le.mpr concrete)]
    simp_all [BitVec.add_assoc]
    unfold referenceMemory output
    apply congrArg (s.mem.writeSize .q (s.regs.get .rdx))
    have packed := packedOffset_eq (params s) (handle s)
    have folded : index (handle s) < (params s).capacity.toNat := present
    rw [mask_word, ← packed, packedOffset, if_pos folded, BitVec.mul_comm, BitVec.add_comm]
    rfl
  · have concrete : (s.mem.readSize .q (s.regs.get .rdi + 8#64)).toNat ≤
        index (s.mem.readSize .q (s.regs.get .rsi)) := present
    simp only [if_pos concrete]
    simp_all [BitVec.add_assoc]
    unfold referenceMemory output
    rw [reference_absent (params s) (handle s) present]
    rfl

end Libp2p.ShellEntry.X86_64
