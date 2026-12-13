import X86.Effects
import Requirements.NoiseOutX86_64Equal
import Proofs.NoiseOutX86_64Concurrency
import Proofs.NoiseOutX86_64

namespace Libp2p.NoiseOut.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem lengthTrace (base : Val) (s : Cpu) :
    (callTrace base s).length = stepsFor s := by
  cases a : fits s <;> cases b : transport s <;> simp [callTrace, path, stepsFor, a, b]

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) : ∃ i : Fin 16, event = eventAt base s i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  have bound : i < 16 := by
    cases a : fits s <;> cases b : transport s <;> simp [path, a, b] at belongs <;> omega
  exact ⟨⟨i, bound⟩, equal.symm⟩

private theorem accesses (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨site, rfl⟩ := trace_member member
  dsimp only [eventAt] at known
  split at known
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl (connField s 152 i.val (by have h := i.isLt; change i.val < 8 at h; unfold connectionExtent; omega)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inl ⟨i, rfl⟩))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl (connField s 152 i.val (by have h := i.isLt; change i.val < 8 at h; unfold connectionExtent; omega)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl (connField s 8 i.val (by have h := i.isLt; change i.val < 8 at h; unfold connectionExtent; omega)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl (connField s 1624 i.val (by have h := i.isLt; change i.val < 8 at h; unfold connectionExtent; omega)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr (.inr ⟨i, rfl⟩)))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr (.inr ⟨i, rfl⟩)))
  · simp at known

private theorem effectAmbient (i : Nat) (bound : i < 16) (s : Cpu) :
    ambient (effect i s) = ambient s ∧ (effect i s).oracle.bits = s.oracle.bits := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem routeEffects {base : Val} {start s t : Cpu} {sites}
    (route : Route base start s sites t) :
    ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  induction route with
  | done => exact ⟨rfl, rfl⟩
  | @visit before final i rest bound _ _ _ _ _ _ _ _ ih =>
    have effect := effectAmbient i bound before
    exact ⟨ih.1.trans effect.1, ih.2.trans effect.2⟩

private theorem effectKept (i : Nat) (bound : i < 16) (s : Cpu)
    (r : GPR) (kept : r ∉ [GPR.rax, .rcx, .r8, .rsp]) :
    (effect i s).regs.get r = s.regs.get r := by
  have not0 : r ≠ .rax := fun eq => kept (by simp [eq])
  have not1 : r ≠ .rcx := fun eq => kept (by simp [eq])
  have not2 : r ≠ .r8 := fun eq => kept (by simp [eq])
  have not3 : r ≠ .rsp := fun eq => kept (by simp [eq])
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases r <;> first | contradiction | rfl

private theorem routeKept {base : Val} {start s t : Cpu} {sites}
    (route : Route base start s sites t) (r : GPR) (kept : r ∉ [GPR.rax, .rcx, .r8, .rsp]) :
    t.regs.get r = s.regs.get r := by
  induction route with
  | done => rfl
  | @visit before final i rest bound _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (effectKept i bound before r kept)

private theorem quiet_frame (s : Cpu) (address : Val) (away : ¬ writeFootprint s address) :
    (expectedMemory s).read address = s.mem.read address := by
  have disjoint (p : Val) (subset : ∀ i : Fin 8, writeFootprint s (p + BitVec.ofNat 64 i.val)) :
      ∀ i < 8, address ≠ p + BitVec.ofNat 64 i := by
    intro i inside eq
    exact away (eq ▸ subset ⟨i, inside⟩)
  have d1 := disjoint _ (fun i => .inl ⟨i, rfl⟩)
  have d2 := disjoint _ (fun i => .inr (.inl ⟨i, rfl⟩))
  have d3 := disjoint _ (fun i => .inr (.inr ⟨i, rfl⟩))
  unfold expectedMemory
  cases result s with
  | full => rfl
  | reserved o n =>
    cases transport s <;> simp only [Bool.false_eq_true, if_false, if_true, Mem.writeSize, Size.bytes] <;>
      rw [writeN_outside _ _ _ _ 8 d3] <;> try rw [writeN_outside _ _ _ _ 8 d2]
    all_goals exact writeN_outside _ _ _ _ 8 d1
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


private theorem concurrency : ConcurrencyClaim := by
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ accesses base s event observed _ present ⟨i, inside⟩)
  obtain ⟨serial, route, dest, status, mem, sp, running⟩ := actualRoute base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule route.trace slots size code data
  have frame := writes_frame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have live := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, status], rip.trans dest, by rw [regs, sp], live.trans running, ?_⟩
  intro a sheltered
  rw [same.2, writes_cell _ _ _ (fun w member eq => (peers w member).2 (eq ▸ sheltered)), mem]

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List Event}
    (run : Retires base trace s t) : Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : Runs base n s t) (b : Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail


theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, route, _, status, mem, _, _⟩ := actualRoute base s entry
    refine ⟨final, route.trace, status, mem, ?_, ?_⟩
    · intro failure
      exact mem.trans (expected_on_shortage s entry.valid failure).2
    · intro fit
      rw [mem, (expected_on_success s entry.valid fit).2, readSize_writeSize_q]
  · intro base s entry
    obtain ⟨final, route, dest, _, _, sp, running⟩ := actualRoute base s entry
    exact ⟨final, route.trace, dest, sp, running, routeKept route, (routeEffects route).1⟩
  · intro base s entry
    obtain ⟨final, route, _, _, mem, _, _⟩ := actualRoute base s entry
    exact ⟨final, route.trace, fun a away => (congrArg (fun m : Mem => m.read a) mem).trans
      (quiet_frame s a away), accesses base s⟩
  · intro base s entry
    obtain ⟨final, route, dest, _, _, _, _⟩ := actualRoute base s entry
    have run : Run base s final := route.trace
    have actual : Runs base (stepsFor s) s final := lengthTrace base s ▸ actual_steps run
    refine ⟨final, run, actual, dest, fun _ steps => runs_deterministic steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et conn input out stack _ occupancy request trans
    obtain ⟨sf, sr, _⟩ := actualRoute base s es
    obtain ⟨tf, tr, _⟩ := actualRoute base t et
    have controls : path s = path t := by simp [path, fits, occupancy, request, trans]
    refine ⟨sf, tf, sr.trace, tr.trace, ?_⟩
    unfold callTrace
    rw [controls]
    apply List.map_congr_left
    intro i _
    simp only [eventAt, conn, input, out, stack]
  · intro base s entry
    obtain ⟨final, route, _, status, mem, _, _⟩ := actualRoute base s entry
    exact ⟨final, route.trace, mem, status, (routeEffects route).1, (routeEffects route).2⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨final, route, _⟩ := actualRoute base s entry
    exact ⟨final, route.trace, lengthTrace base s⟩
  · intro base s entry
    obtain ⟨final, route, _, _, _, _, running⟩ := actualRoute base s entry
    exact ⟨final, route.trace, running, (routeEffects route).1, (routeEffects route).2⟩

#print axioms equal

end Libp2p.NoiseOut.X86_64
