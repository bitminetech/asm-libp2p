import X86.Effects
import Requirements.ShellAddressX86_64Equal
import Proofs.ShellAddressX86_64Concurrency

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout)
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.X86_64 (applyStateWrites StateEq ambient)
set_option maxHeartbeats 1800000


private def needed : Nat → Nat
  | 5 | 17 => 2
  | 8 => 16
  | 9 => 24
  | 20 => 8
  | 25 => 4
  | _ => 0

private theorem pathBound (k : PathKind) : ∀ i ∈ path k, i < 35 := by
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
    ∃ i : Fin 35, i.val ∈ path (classify layout (value s)) ∧
      event = eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  exact ⟨⟨i, pathBound _ i belongs⟩, belongs, eq.symm⟩

private theorem accesses (layout : Layout) (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace layout base s)
    (access : Access) (seen : access ∈ event.2) (i : Fin access.2.2) :
    DataRange s access.1 (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨⟨k, bound⟩, site, rfl⟩ := trace_member member
  have native : needed k ≤ nativeExtent s := Nat.le_trans (pathNative _ _ site) (classifyExtent _ _)
  have listed : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eventAt, List.mem_cons, List.not_mem_nil, or_false] at seen
  · subst access
    exact Or.inr (Or.inl ⟨i, rfl⟩)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 0 2 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 8 8 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 16 8 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 0 2 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 4 4 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 2 2 (nativeExtent s) native i.val i.isLt)
  · subst access
    exact spanWithin s.regs.rdx 0 8 32 (by decide) i.val i.isLt
  · subst access
    exact spanWithin s.regs.rdx 8 8 32 (by decide) i.val i.isLt
  · subst access
    exact spanWithin s.regs.rdx 16 8 32 (by decide) i.val i.isLt
  · subst access
    exact spanWithin s.regs.rdx 24 8 32 (by decide) i.val i.isLt
  · subst access
    exact Or.inr (Or.inr ⟨i, rfl⟩)
  · subst access
    exact Or.inr (Or.inr ⟨i, rfl⟩)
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

private theorem concurrency (layout : Layout) : ConcurrencyClaim layout := by
  intro base s entry slots size peers
  have code w (member : w ∈ slots.flatten) (i : Nat) (inside : i < (image layout).length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun hit => (peers w member).2 (.inl (.inr (.inr (.inr ⟨⟨i, inside⟩, hit.symm⟩))))
  have data w (member : w ∈ slots.flatten) event (observed : event ∈ callTrace layout base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro hit
    have position := accesses layout base s event observed (write,p,n) present ⟨i, inside⟩
    apply (peers w member).2
    cases write
    · rcases (show InBytes _ s.regs.rdi (nativeExtent s) ∨ InBytes _ s.regs.rsi 4 ∨ InBytes _ s.regs.rsp 8 from position) with h | h | h
      · exact .inl (.inl (hit ▸ h))
      · exact .inl (.inr (.inl (hit ▸ h)))
      · exact .inl (.inr (.inr (.inl (hit ▸ h))))
    · exact .inr (.inl (hit ▸ (show Output s _ from position)))
  obtain ⟨serial, facts, mem, result, run⟩ := executes entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans result, rip.trans facts.pc,
    (congrArg Regs.rsp regs).trans facts.sp, status.trans facts.running, ?_⟩
  intro a owned
  rw [same.2, writes_cell _ _ _ (fun w member hit => (peers w member).2 (.inr (.inl (hit ▸ owned)))), mem]

private theorem steps {layout : Layout} {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires layout base events s t) : Runs layout base events.length s t := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    cases one with
    | exec running fetched => exact .next running fetched ih

private theorem deterministic {layout : Layout} {base : Val} {n : Nat} {s l r : Cpu}
    (left : Runs layout base n s l) (right : Runs layout base n s r) : l = r := by
  induction left generalizing r with
  | done => cases right; rfl
  | next _ fetched _ ih =>
    cases right with
    | next _ other tail =>
      rw [fetched] at other
      cases other
      exact ih tail


theorem trace_bound (layout : Layout) (base : Val) (s : Cpu) : count layout base s ≤ 28 := by
  unfold count callTrace traceEvents
  rw [List.length_map]
  cases classify layout (value s) <;> decide

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨f, _, mem, result, run⟩ := executes entry
    refine ⟨f, run, result, mem, ?_⟩
    intro failure
    rw [mem, resultMemory, failure]
  · intro base s entry
    obtain ⟨f, facts, _, _, run⟩ := executes entry
    exact ⟨f, run, facts.pc, facts.sp, facts.running, facts.reg⟩
  · intro base s entry
    obtain ⟨f, facts, _, _, run⟩ := executes entry
    exact ⟨f, run, facts.frame, accesses layout base s⟩
  · intro base s entry
    obtain ⟨f, facts, _, _, run⟩ := executes entry
    have actual := steps run
    refine ⟨f, run, actual, facts.pc, fun _ g => deterministic g actual, ?_⟩
    intro event observed
    obtain ⟨i, _, rfl⟩ := trace_member observed
    have fit : i.val < (offsets layout).length := by rw [offsetBound]; exact i.isLt
    have off : (offsets layout)[i.val] ∈ offsets layout := List.getElem_mem fit
    simpa only [eventAt, getElem!_pos (offsets layout) i.val fit] using (entry.returnOutside _ off).symm
  · exact concurrency layout
  · intro base s t es et input length output stack _ selector
    obtain ⟨f, _, _, _, fs⟩ := executes es
    obtain ⟨g, _, _, _, gt⟩ := executes et
    exact ⟨f, g, fs, gt, by simp only [callTrace, traceEvents, input, length, output, stack, selector]⟩
  · intro base s entry
    obtain ⟨f, facts, mem, status, run⟩ := executes entry
    exact ⟨f, run, mem, status, facts.environment, facts.oracleBits⟩
  · refine ⟨by cases layout <;> decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨f, _, _, _, run⟩ := executes entry
    exact ⟨f, run, steps run, trace_bound layout base s⟩
  · intro base s entry
    obtain ⟨f, facts, _, _, run⟩ := executes entry
    exact ⟨f, run, facts.running, facts.environment⟩

theorem Linux.equal : Discv5.Baseline.Equal X86_64.Linux.requirements := X86_64.equal .linux
theorem MacOS.equal : Discv5.Baseline.Equal X86_64.MacOS.requirements := X86_64.equal .macos
theorem Windows.equal : Discv5.Baseline.Equal X86_64.Windows.requirements := X86_64.equal .windows

#print axioms Linux.equal
#print axioms MacOS.equal
#print axioms Windows.equal

end Libp2p.ShellAddress.X86_64
