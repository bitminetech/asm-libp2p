import Proofs.ShellLayoutX86_64
import X86.Effects
import Requirements.ShellLayoutX86_64Equal
import Proofs.ShellLayoutX86_64Concurrency

namespace Libp2p.ShellLayout.X86_64
open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient Preserved StateEq writeN_outside)

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin offsets.length, event =
      eventAt base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rsp) i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  unfold path at belongs
  split at belongs <;> (try split at belongs) <;> (try split at belongs) <;> (try split at belongs)
  all_goals simp [List.mem_range, List.mem_append] at belongs
  all_goals simp only [offsets, List.length_cons, List.length_nil]
  all_goals omega

private theorem accesses (base : Val) (s : Cpu) (event) (member : event ∈ callTrace base s)
    (write : Bool) (p : Val) (n : Nat) (known : (write,p,n) ∈ event.2) :
    n = 8 ∧
      (if write then Field s.regs.rsi p else p = s.regs.rdi ∨ p = s.regs.rdi + 8#64 ∨ p = s.regs.rsp) := by
  obtain ⟨i, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  all_goals simp_all [Regs.get, Field]

private theorem enough_room (s : Cpu) (n : Nat) (success : reference (params s) = .ok n) :
    n < 2 ^ 64 ∧ n % 8 = 0 := by
  unfold reference at success
  split at success
  · simp at success
    rw [← success]
    exact ⟨contextBytes_fits _ (by assumption), contextBytes_aligned _ _⟩
  · cases success

private theorem preserved_trans {a b c : Regs} (ab : Preserved a b) (bc : Preserved b c) :
    Preserved a c := by
  rcases ab with ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
  rcases bc with ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
  exact ⟨b1.trans c1,b2.trans c2,b3.trans c3,b4.trans c4,b5.trans c5,b6.trans c6,b7.trans c7,b8.trans c8⟩

private theorem checked_frame (s : Cpu) (destination : Val) :
    Preserved (s.setRipChecked destination).regs s.regs ∧
    ambient (s.setRipChecked destination) = ambient s := by
  unfold Cpu.setRipChecked
  split <;> (try unfold Cpu.halt) <;> (try split) <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
private theorem register_step {base : Val} {s t : Cpu} {event}
    (current : ObservedStep base s t event) :
    Preserved t.regs s.regs ∧ ambient t = ambient s := by
  cases current with
  | exec index running fetched =>
    have leaf := List.getElem_mem (l := instructions) index.isLt
    generalize instructions[index.val] = inst at leaf ⊢
    simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd,
      List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try simp only [mov_reg, mov_imm, add_reg, add_imm, and_imm, zero_reg32, lea_disp,
      mul_register, mul_immediate, test_zero, compare_immediate, conditional_branch,
      mov_load, mov_store, running]
    all_goals try solve | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    all_goals
      first
      | split
        · exact checked_frame _ _
        · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      | simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
        split <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

private theorem register_run {base : Val} {s t : Cpu} {events}
    (run : Retires base events s t) : Preserved t.regs s.regs ∧ ambient t = ambient s := by
  induction run with
  | done => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | next current tail ih =>
    have localFrame := register_step current
    exact ⟨preserved_trans ih.1 localFrame.1, ih.2.trans localFrame.2⟩

private theorem writes_frame (s : Cpu) (writes : List (Val × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.rip = s.rip ∧ final.ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w rest ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem writes_cell (s : Cpu) (writes : List (Val × BitVec 8)) (address : Val)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read address = s.mem.read address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read address = _
    rw [ih _ (fun w member => separate w (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (separate w List.mem_cons_self)

private theorem bound (s : Cpu) (base : Val) : (callTrace base s).length ≤ 28 := by
  simpa [callTrace] using path_bounded (params s)

private theorem actual (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base (callTrace base s).length s (finalState s) := by
  simpa [callTrace] using actual_steps base s entry

private theorem read_first (m : Mem) (a v : Val) (d : Nat) (lo : 8 ≤ d) (hi : d ≤ 40) :
    (m.writeSize .q (a + BitVec.ofNat 64 d) v).readSize .q a = m.readSize .q a := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi'
  apply writeN_outside _ _ _ _ 8
  intro j hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have e := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    have proof := refinement base s entry
    refine ⟨finalState s, observed_steps base s entry, proof.1, proof.2.1, ?_⟩
    have result := proof.2.1
    unfold referenceMemory at result
    cases answer : reference (params s) with
    | invalidConfig => simpa only [answer] using result
    | ok n =>
      have finite := enough_room s n answer
      refine ⟨finite.1, finite.2, ?_⟩
      simp only [answer] at result
      rw [result]
      dsimp only [writeLayout]
      rw [read_first _ _ _ 40 (by decide) (by decide)]
      rw [read_first _ _ _ 32 (by decide) (by decide)]
      rw [read_first _ _ _ 24 (by decide) (by decide)]
      rw [read_first _ _ _ 16 (by decide) (by decide)]
      rw [read_first _ _ _ 8 (by decide) (by decide)]
      exact readSize_writeSize_q _ _ _
  · intro base s entry
    have proof := refinement base s entry
    have observed := observed_steps base s entry
    exact ⟨finalState s, observed, proof.2.2.1, proof.2.2.2.1, proof.2.2.2.2, (register_run observed).1⟩
  · intro base s entry
    refine ⟨finalState s, observed_steps base s entry, ?_, accesses base s⟩
    intro a apart
    rw [(refinement base s entry).2.1]
    unfold referenceMemory
    cases reference (params s) with
    | invalidConfig => rfl
    | ok n =>
      dsimp only [writeLayout]
      rw [field_outside _ (a := (s.regs.rsi + 40#64)) (by simp [Field]) _ _ apart]
      rw [field_outside _ (a := (s.regs.rsi + 32#64)) (by simp [Field]) _ _ apart]
      rw [field_outside _ (a := (s.regs.rsi + 24#64)) (by simp [Field]) _ _ apart]
      rw [field_outside _ (a := (s.regs.rsi + 16#64)) (by simp [Field]) _ _ apart]
      rw [field_outside _ (a := (s.regs.rsi + 8#64)) (by simp [Field]) _ _ apart]
      rw [field_outside _ (a := (s.regs.rsi)) (by simp [Field]) _ _ apart]
  · intro base s entry
    have run := actual base s entry
    refine ⟨finalState s, observed_steps base s entry, run, bound s base, (refinement base s entry).2.2.1,
      fun other steps => runs_deterministic steps run, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ offset).symm
  · intro base s entry slots size code input output stack
    have data (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (write : Bool) (p : Val) (n : Nat)
        (present : (write,p,n) ∈ event.2) (i : Nat) (inside : i < n) :
        p + BitVec.ofNat 64 i ≠ w.1 := by
      obtain ⟨rfl, address⟩ := accesses base s event observed write p n present
      cases write
      · simp only [Bool.false_eq_true, if_false] at address
        rcases address with rfl | rfl | rfl
        · exact input w member i (by omega)
        · have apart := input w member (8 + i) (by omega)
          simpa [BitVec.ofNat_add, BitVec.add_assoc] using apart
        · exact stack w member i inside
      · simp only [if_true] at address
        obtain ⟨j,hj,eq⟩ := field_inside address i inside
        rw [eq]
        exact output w member j hj
    have proof := refinement base s entry
    obtain ⟨final, scheduled, same⟩ := retires_schedule (observed_steps base s entry) slots size code data
    have frame := writes_frame (finalState s) slots.flatten
    have regs := (congrArg Cpu.regs same.1).trans frame.1
    have rip := (congrArg Cpu.rip same.1).trans frame.2.1
    have status := (congrArg Cpu.ms same.1).trans frame.2.2
    refine ⟨final, scheduled, by rw [regs, proof.1], rip.trans proof.2.2.1,
      by rw [regs, proof.2.2.2.1], status.trans proof.2.2.2.2, ?_⟩
    intro i inside
    rw [same.2, writes_cell _ _ _ (fun w member => output w member i inside), proof.2.1]
  · intro base s t es et input output stack _ paramsEq
    refine ⟨finalState s, finalState t, observed_steps base s es, observed_steps base t et, ?_⟩
    simp [callTrace, Regs.get, input, output, stack, paramsEq]
  · intro base s entry
    have proof := refinement base s entry
    have observed := observed_steps base s entry
    exact ⟨finalState s, observed, proof.2.1, proof.1, (register_run observed).2⟩
  · exact ⟨by decide +kernel, fun base s entry =>
      ⟨finalState s, observed_steps base s entry, actual base s entry, bound s base⟩⟩
  · intro base s entry
    have observed := observed_steps base s entry
    exact ⟨finalState s, observed, (register_run observed).2⟩

end Libp2p.ShellLayout.X86_64
