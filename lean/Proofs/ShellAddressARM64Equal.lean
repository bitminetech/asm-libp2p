import Requirements.ShellAddressARM64Equal
import Proofs.ShellAddressARM64Concurrency

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr Access MemoryAccess EventSeparate covers_offset)
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 StepsN)


private def needed : Nat → Nat
  | 5 | 16 => 2
  | 9 => 24
  | 20 => 8
  | 25 => 4
  | _ => 0

private theorem pathBound (k : PathKind) : ∀ i ∈ path k, i < 33 := by
  cases k <;> decide +kernel

private theorem pathNative (k : PathKind) : ∀ i ∈ path k,
    needed i ≤ match k with
      | .invalidExtent => 0
      | .invalidIPv4 | .ipv4 => 16
      | _ => 28 := by cases k <;> decide +kernel

private theorem classifyExtent (layout : Layout) (v : NativeValue) :
    (match classify layout v with
      | .invalidExtent => 0
      | .invalidIPv4 | .ipv4 => 16
      | _ => 28) ≤ v.extent.toNat := by
  by_cases four : hasIPv4Extent v = true
  · have valid : v.extent = 16 := by simpa only [hasIPv4Extent, beq_iff_eq] using four
    rw [valid, classify, if_pos four]
    by_cases selected : validIPv4 layout v = true <;> simp [selected]
  · by_cases six : hasIPv6Extent v = true
    · have valid : v.extent = 28 := by simpa only [hasIPv6Extent, beq_iff_eq] using six
      rw [valid, classify, if_neg four, if_pos six]
      by_cases selected : validIPv6 layout v = true
      · rw [if_pos selected]
        by_cases nz : (v.low != 0) = true
        · rw [if_pos nz]
          decide
        · rw [if_neg nz]
          by_cases mapped : isMapped v = true <;> simp [mapped]
      · rw [if_neg selected]
        decide
    · rw [classify, if_neg four, if_neg six]
      exact Nat.zero_le _

private theorem trace_member {layout base s event} (member : event ∈ callTrace layout base s) :
    ∃ i : Fin 33, i.val ∈ path (classify layout (value s)) ∧
        event = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  exact ⟨⟨i, pathBound _ i belongs⟩, belongs, eq.symm⟩

private theorem accesses (layout : Layout) (base : Addr) (s : State) (event)
    (member : event ∈ callTrace layout base s) (e : MemoryAccess) (seen : e ∈ event.2) (i : Fin e.width) :
    DataRange s e.write (e.address + BitVec.ofNat 64 i.val) := by
  obtain ⟨⟨k, bound⟩, site, rfl⟩ := trace_member member
  have native : needed k ≤ nativeExtent s := Nat.le_trans (pathNative _ _ site) (classifyExtent _ _)
  have listed : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eventAt, List.mem_cons, List.not_mem_nil, or_false] at seen
  · subst e
    exact Or.inr ⟨i, rfl⟩
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x0) 0 2 (nativeExtent s) native i)
  · rcases seen with first | second
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x0) 8 8 (nativeExtent s) (by change 24 ≤ _ at native; omega) i)
    · subst e
      exact Or.inl (covers_offset (s.readReg64 .x0) 16 8 (nativeExtent s) native i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x0) 0 2 (nativeExtent s) native i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x0) 4 4 (nativeExtent s) native i)
  · subst e
    exact Or.inl (covers_offset (s.readReg64 .x0) 2 2 (nativeExtent s) native i)
  · rcases seen with first | second
    · subst e
      exact covers_offset (s.readReg64 .x2) 0 8 32 (by decide) i
    · subst e
      exact covers_offset (s.readReg64 .x2) 8 8 32 (by decide) i
  · rcases seen with first | second
    · subst e
      exact covers_offset (s.readReg64 .x2) 16 8 32 (by decide) i
    · subst e
      exact covers_offset (s.readReg64 .x2) 24 8 32 (by decide) i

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


private theorem traceBound (layout : Layout) (base : Addr) (s : State) :
    (callTrace layout base s).length ≤ 25 := by
  unfold callTrace traceEvents
  rw [List.length_map]
  cases classify layout (value s) <;> decide

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨f, _, mem, status, _, run⟩ := executes entry
    refine ⟨f, run, status, mem, ?_⟩
    intro bad
    rw [mem, resultMemory, bad]
  · intro base s entry
    obtain ⟨f, hf, _, _, returned, run⟩ := executes entry
    exact ⟨f, run, returned, hf.sp, hf.running, hf.reg⟩
  · intro base s entry
    obtain ⟨f, hf, _, _, _, run⟩ := executes entry
    exact ⟨f, run, hf.memory.2, hf.memory.1, accesses layout base s⟩
  · intro base s entry
    obtain ⟨f, _, _, _, returned, run⟩ := executes entry
    have actual := steps run
    refine ⟨f, run, actual, returned, fun _ other => deterministic other actual, ?_⟩
    intro event member
    obtain ⟨i, _, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm
  · intro base s entry slots size peers
    obtain ⟨f, _, mem, _, _, run⟩ := executes entry
    have safe w (peer : w ∈ slots.flatten) event (member : event ∈ callTrace layout base s) :
        EventSeparate event w.1 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := trace_member member
        intro j hit
        apply (peers w peer).2
        exact .inl (hit ▸ covers_offset base (4 * i.val) 4 132 (by have := i.isLt; omega) j)
      · intro e seen i hit
        have bounds := accesses layout base s event member e seen i
        apply (peers w peer).2
        cases h : e.write
        · rcases (show InBytes _ _ _ ∨ InBytes _ _ _ by simpa only [DataRange, h, Bool.false_eq_true, if_false] using bounds) with l | r
          · exact .inr (.inl (hit ▸ l))
          · exact .inr (.inr (.inl (hit ▸ r)))
        · exact .inr (.inr (.inr (.inl (hit ▸ (show OutputRange s _ by simpa only [DataRange, h, if_true] using bounds)))))
    refine ⟨f, run, mem, retires_schedule run slots size safe, ?_⟩
    intro a within
    rw [write_cells f slots.flatten a, mem]
    intro w peer same
    exact (peers w peer).2 (.inr (.inr (.inr (.inl (same ▸ within)))))
  · intro base s t es et input extent output _ selector
    obtain ⟨f, _, _, _, _, fs⟩ := executes es
    obtain ⟨g, _, _, _, _, gt⟩ := executes et
    exact ⟨f, g, fs, gt, by simp only [callTrace, traceEvents, input, extent, output, selector]⟩
  · intro base s entry
    obtain ⟨f, hf, mem, status, _, run⟩ := executes entry
    exact ⟨f, run, mem, status, hf.environment⟩
  · refine ⟨by cases layout <;> decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨f, _, _, _, _, run⟩ := executes entry
    exact ⟨f, run, steps run, traceBound layout base s⟩
  · intro base s entry
    obtain ⟨f, hf, _, _, _, run⟩ := executes entry
    have same : (ambient f).trace = (ambient s).trace := congrArg State.trace hf.environment
    exact ⟨f, run, same, hf.environment⟩

theorem Linux.equal : Discv5.Baseline.Equal ARM64.Linux.requirements := ARM64.equal .linux
theorem MacOS.equal : Discv5.Baseline.Equal ARM64.MacOS.requirements := ARM64.equal .macos
theorem Windows.equal : Discv5.Baseline.Equal ARM64.Windows.requirements := ARM64.equal .windows

#print axioms Linux.equal
#print axioms MacOS.equal
#print axioms Windows.equal

end Libp2p.ShellAddress.ARM64
