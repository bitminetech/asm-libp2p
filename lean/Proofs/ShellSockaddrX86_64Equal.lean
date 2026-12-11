import X86.Effects
import Requirements.ShellSockaddrX86_64Equal
import Proofs.ShellSockaddrX86_64Concurrency

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.X86_64 (applyStateWrites StateEq ambient)
set_option maxHeartbeats 1800000

private theorem trace_member {base : Val} {s : Cpu} {event} (member : event ∈ callTrace base s) :
    ∃ i : Fin 26, event = eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  cases selected : isIPv6 s <;> simp [path, selected, List.mem_range', List.mem_range] at belongs <;> omega

private theorem accesses (base : Val) (s : Cpu) (event) (member : event ∈ callTrace base s)
    (access : Access) (seen : access ∈ event.2) (i : Fin access.2.2) :
    DataRange s access.1 (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨⟨k, bound⟩, rfl⟩ := trace_member member
  have listed : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eventAt, List.mem_cons, List.not_mem_nil, or_false] at seen
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 0 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 8 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 0 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 8 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 16 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 24 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 0 2 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 2 2 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 16 4 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 4 4 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inr ⟨i, rfl⟩
  · subst access
    exact Or.inr ⟨i, rfl⟩
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 0 2 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 2 2 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 16 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 8 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rdi 24 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inl (spanWithin s.regs.rsi 16 8 32 (by decide) i.val i.isLt)
  · subst access
    exact Or.inr ⟨i, rfl⟩
  · subst access
    exact Or.inr ⟨i, rfl⟩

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
    fun hit => (peers w member).2 (.inl (.inr (.inr ⟨⟨i, inside⟩, hit.symm⟩)))
  have data w (member : w ∈ slots.flatten) event (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro hit
    have position := accesses base s event observed (write,p,n) present ⟨i, inside⟩
    apply (peers w member).2
    cases write
    · rcases (show InBytes _ s.regs.rdi 32 ∨ InBytes _ s.regs.rsp 8 from position) with h | h
      · exact .inl (.inl (hit ▸ h))
      · exact .inl (.inr (.inl (hit ▸ h)))
    · exact .inr (hit ▸ (show Output s _ from position))
  obtain ⟨serial, facts, mem, run⟩ := invoke entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans facts.status, rip.trans facts.returned,
    (congrArg Regs.rsp regs).trans facts.stack, status.trans facts.running, ?_⟩
  intro a owned
  rw [same.2, writes_cell _ _ _ (fun w member hit => (peers w member).2 (.inr (hit ▸ owned))), mem]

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

theorem trace_length (base : Val) (s : Cpu) : (callTrace base s).length = count s := by
  cases selected : isIPv6 s <;> simp [callTrace, traceEvents, path, count, selected]

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨f, facts, mem, run⟩ := invoke entry
    refine ⟨f, run, facts.status, mem, ?_⟩
    rw [mem, referenceMemory, readSize_writeSize_q]
  · intro base s entry
    obtain ⟨f, facts, _, run⟩ := invoke entry
    exact ⟨f, run, facts.returned, facts.stack, facts.running, facts.reg⟩
  · intro base s entry
    obtain ⟨f, facts, _, run⟩ := invoke entry
    exact ⟨f, run, facts.memory, accesses base s⟩
  · intro base s entry
    obtain ⟨f, facts, _, run⟩ := invoke entry
    have actual := steps run
    rw [trace_length] at actual
    refine ⟨f, run, actual, trace_length base s, facts.returned, fun _ g => deterministic g actual, ?_⟩
    intro event observed
    obtain ⟨i, rfl⟩ := trace_member observed
    have off : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
    exact (by simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ off).symm)
  · exact concurrency layout
  · intro base s t es et input output length stack _ selector
    obtain ⟨f, _, _, fs⟩ := invoke es
    obtain ⟨g, _, _, gt⟩ := invoke et
    exact ⟨f, g, fs, gt, by simp only [callTrace, traceEvents, input, output, length, stack, selector]⟩
  · intro base s entry
    obtain ⟨f, facts, mem, run⟩ := invoke entry
    exact ⟨f, run, mem, facts.status, facts.environment, facts.oracleBits⟩
  · refine ⟨by cases layout <;> decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨f, _, _, run⟩ := invoke entry
    exact ⟨f, run, by simpa only [trace_length] using steps run⟩
  · intro base s entry
    obtain ⟨f, facts, _, run⟩ := invoke entry
    exact ⟨f, run, facts.running, facts.environment⟩

theorem Linux.equal : Discv5.Baseline.Equal X86_64.Linux.requirements := X86_64.equal .linux
theorem MacOS.equal : Discv5.Baseline.Equal X86_64.MacOS.requirements := X86_64.equal .macos
theorem Windows.equal : Discv5.Baseline.Equal X86_64.Windows.requirements := X86_64.equal .windows

#print axioms Linux.equal
#print axioms MacOS.equal
#print axioms Windows.equal

end Libp2p.ShellSockaddr.X86_64
