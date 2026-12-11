import Requirements.ShellSockaddrARM64Equal
import Proofs.ShellSockaddrARM64Concurrency

namespace Libp2p.ShellSockaddr.ARM64
open Arm64
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 StepsN)

private theorem trace_member {base s event} (member : event ∈ callTrace base s) :
    ∃ i : Fin 25, event = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  cases selected : isIPv6 s <;> simp [path, selected, List.mem_range', List.mem_range] at belongs <;> omega

private theorem accesses (base : Addr) (s : State) (event) (member : event ∈ callTrace base s)
    (e : MemoryAccess) (seen : e ∈ event.2) (i : Fin e.width) :
    DataRange s e.write (e.address + BitVec.ofNat 64 i.val) := by
  obtain ⟨⟨k, bound⟩, rfl⟩ := trace_member member
  have listed : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eventAt, List.mem_cons, List.not_mem_nil, or_false] at seen
  · subst e
    exact covers_offset (s.readReg64 .x0) 0 8 32 (by decide) i
  · subst e
    exact covers_offset (s.readReg64 .x0) 8 8 32 (by decide) i
  · rcases seen with first | second
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 0 8 32 (by decide) i)
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 8 8 32 (by decide) i)
  · rcases seen with first | second
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 16 8 32 (by decide) i)
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 24 8 32 (by decide) i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x1) 0 2 32 (by decide) i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x1) 2 2 32 (by decide) i)
  · subst e
    exact covers_offset (s.readReg64 .x0) 16 4 32 (by decide) i
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x1) 4 4 32 (by decide) i)
  · subst e
    exact Or.inr ⟨i, rfl⟩
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x1) 0 2 32 (by decide) i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x1) 2 2 32 (by decide) i)
  · rcases seen with first | second
    · subst e
      exact covers_offset (s.readReg64 .x0) 16 8 32 (by decide) i
    · subst e
      exact covers_offset (s.readReg64 .x0) 24 8 32 (by decide) i
  · rcases seen with first | second
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 8 8 32 (by decide) i)
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x1) 16 8 32 (by decide) i)
  · subst e
    exact Or.inr ⟨i, rfl⟩

private theorem write_cells (s : State) (writes : List (Addr × BitVec 8)) (address : Addr)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun w member => separate w (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w List.mem_cons_self]

private theorem steps {layout : Layout} {base : Addr} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t) :
    StepsN (program layout base) events.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec running fetched => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem step_deterministic (layout : Layout) (base : Addr) {s l r : State}
    (left : Step (program layout base) s l) (right : Step (program layout base) s r) : l = r := by
  have hooks (pc : Addr) : (program layout base).externAt? pc = none := rfl
  cases left <;> cases right <;> simp_all [hooks]

private theorem deterministic {layout : Layout} {base : Addr} {n : Nat} {s l r : State}
    (left : StepsN (program layout base) n s l) (right : StepsN (program layout base) n s r) :
    l = r := by
  induction left generalizing r with
  | refl => cases right; rfl
  | step one _ ih =>
    cases right with
    | step other tail =>
      have same := step_deterministic layout base one other
      subst same
      exact ih tail

theorem trace_length (base : Addr) (s : State) : (callTrace base s).length = 16 := by
  cases selected : isIPv6 s <;> simp [callTrace, path, selected]

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨f, hf, mem, run⟩ := invoke entry
    refine ⟨f, run, hf.status, mem, ?_⟩
    rw [mem, referenceMemory, read64_after_write64]
  · intro base s entry
    obtain ⟨f, hf, _, run⟩ := invoke entry
    exact ⟨f, run, hf.returned, hf.stack, hf.running, hf.reg⟩
  · intro base s entry
    obtain ⟨f, hf, _, run⟩ := invoke entry
    exact ⟨f, run, hf.memory.2, hf.memory.1, accesses base s⟩
  · intro base s entry
    obtain ⟨f, hf, _, run⟩ := invoke entry
    have actual := steps run
    rw [trace_length] at actual
    refine ⟨f, run, actual, hf.returned, fun _ other => deterministic other actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm
  · intro base s entry slots size peers
    obtain ⟨f, _, mem, run⟩ := invoke entry
    have safe w (peer : w ∈ slots.flatten) event (member : event ∈ callTrace base s) :
        EventSeparate event w.1 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, rfl⟩ := trace_member member
        intro j hit
        apply (peers w peer).2
        exact .inl (hit ▸ covers_offset base (4 * i.val) 4 100 (by have := i.isLt; omega) j)
      · intro e seen i hit
        have bounds := accesses base s event member e seen i
        apply (peers w peer).2
        cases h : e.write
        · exact .inr (.inl (hit ▸ (show InBytes _ _ _ by simpa only [DataRange, h,
            Bool.false_eq_true, if_false] using bounds)))
        · rcases (show OutputRange s _ by simpa only [DataRange, h, if_true] using bounds) with l | r
          · exact .inr (.inr (.inl (hit ▸ l)))
          · exact .inr (.inr (.inr (.inl (hit ▸ r))))
    refine ⟨f, run, mem, retires_schedule run slots (by rw [trace_length]; exact size) safe, ?_⟩
    intro a within
    rw [write_cells f slots.flatten a, mem]
    intro w peer same
    apply (peers w peer).2
    rcases within with l | r
    · exact .inr (.inr (.inl (same ▸ l)))
    · exact .inr (.inr (.inr (.inl (same ▸ r))))
  · intro base s t es et input output length _ selector
    obtain ⟨f, _, _, fs⟩ := invoke es
    obtain ⟨g, _, _, gt⟩ := invoke et
    exact ⟨f, g, fs, gt, by simp only [callTrace, input, output, length, selector]⟩
  · intro base s entry
    obtain ⟨f, hf, mem, run⟩ := invoke entry
    exact ⟨f, run, mem, hf.status, hf.environment⟩
  · refine ⟨by cases layout <;> decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨f, _, _, run⟩ := invoke entry
    exact ⟨f, run, by simpa only [trace_length] using steps run⟩
  · intro base s entry
    obtain ⟨f, hf, _, run⟩ := invoke entry
    have same : (ambient f).trace = (ambient s).trace := congrArg State.trace hf.environment
    exact ⟨f, run, same, hf.environment⟩

theorem Linux.equal : Discv5.Baseline.Equal ARM64.Linux.requirements := ARM64.equal .linux
theorem MacOS.equal : Discv5.Baseline.Equal ARM64.MacOS.requirements := ARM64.equal .macos
theorem Windows.equal : Discv5.Baseline.Equal ARM64.Windows.requirements := ARM64.equal .windows

#print axioms Linux.equal
#print axioms MacOS.equal
#print axioms Windows.equal

end Libp2p.ShellSockaddr.ARM64
