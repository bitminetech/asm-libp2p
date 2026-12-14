import Requirements.QAckedX86_64
import Proofs.QStreamOfX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open QStreamBind (stateStartField stateCountField mapField)

variable [placement : Placement]

set_option maxHeartbeats 2200000

omit placement in
theorem spill_agree (base : Val) (s : Cpu) (m : Mem) (i : Fin 15)
    {p : Val} {n : Nat} (sep : Disjoint p n (frame s) 120) :
    Agree (spill base s m i) m p n := by
  apply Agree.writeWord (fun _ _ => rfl)
  intro a data stack
  exact sep a data (subspan (show 8 * i.val + 8 ≤ 120 by have := i.isLt; omega) stack)

omit placement in
theorem spent_agree (base : Val) (s : Cpu) (k : Nat) {p : Val} {n : Nat}
    (sep : Disjoint p n (frame s) 120) : Agree (spent base s k) s.mem p n := by
  unfold spent
  generalize ([13, 12, 11, 10, 9, 8, 5, 0] : List (Fin 15)).take k = is
  suffices ∀ m : Mem, Agree (is.foldl (spill base s) m) m p n from this s.mem
  intro m
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro a inside
    exact (ih _ a inside).trans (spill_agree base s m i sep a inside)

theorem spent_loaded {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (k : Nat) : HasImage base (spent base s k) := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ entry.wrapper
  apply List.map_congr_left
  intro i inside
  rw [spent_agree base s k entry.wrapperFrame _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem spent_leaf {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (k : Nat) : QStreamOf.X86_64.ImageLoaded (leaf base) (spent base s k) := by
  unfold QStreamOf.X86_64.ImageLoaded QStreamOf.X86_64.memoryImage at *
  refine Eq.trans ?_ entry.callee
  apply List.map_congr_left
  intro i inside
  rw [spent_agree base s k entry.calleeFrame _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem Retires.append {base : Val} {left right : List Event} {s t u : Cpu}
    (first : Retires base left s t) (second : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem one {base : Val} {s t : Cpu} {event : Event} (i : Fin 34)
    (running : s.ms = none) (pc : s.rip = site base i) (image : HasImage base s.mem)
    (execution : step instructions[i.val]! s = t)
    (observation : observed s instructions[i.val]! = event) :
    Retires base [event] s t := by
  subst t event
  exact .next (.caller i running pc (fetch_site base s i image pc)) (.done _)

private theorem lift_leaf {base : Val} {trace : List Event} {s t : Cpu}
    (run : QStreamOf.X86_64.Retires (leaf base) trace s t)
    (inside : ∀ event ∈ trace, Span (leaf base) QStreamOf.X86_64.image.length event.1) :
    Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (inside _ (by simp)) step) (ih fun e h => inside e (by simp [h]))

structure Prepared (base : Val) (s t : Cpu) : Prop where
  mem : t.mem = spent base s 8
  code : t.rip = leaf base
  input : t.regs.rsi = slot s 5
  output : t.regs.rdx = slot s 6
  state : t.regs.rdi = node s
  stack : t.regs.rsp = frame s
  running : t.ms = none

structure LookupExit (s t : Cpu) (q : QStreamOf.Lookup) : Prop where
  status : t.regs.rax = 0
  rip : t.rip = s.mem.readSize .q s.regs.rsp
  rsp : t.regs.rsp = s.regs.rsp + 8
  running : t.ms = none
  memory : t.mem = QStreamOf.X86_64.referenceMemory s q
  ambient : VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s
  oracle : t.oracle.bits = s.oracle.bits
  saved : ∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .r8, .r9, .rsp] : List GPR) →
    t.regs.get r = s.regs.get r

omit placement in
private theorem path_bound (q : QStreamOf.Lookup) (i : Nat) (seen : i ∈ QStreamOf.X86_64.path q) :
    i < 20 := by
  unfold QStreamOf.X86_64.path at seen
  split at seen
  · split at seen
    · split at seen
      · split at seen <;> simp at seen <;> omega
      · simp at seen; omega
    · simp at seen; omega
  · simp at seen; omega

theorem lookup_execution {base : Val} {t : Cpu} (q : QStreamOf.Lookup)
    (entry : QStreamOf.X86_64.Entry (leaf base) t q) :
    ∃ u, Retires base (QStreamOf.X86_64.callTrace (leaf base) t q) t u ∧ LookupExit t u q := by
  obtain ⟨u, run, status, rip, rsp, running, mem, ambient, oracle, kept⟩ :=
    QStreamOf.X86_64.executes (leaf base) t q entry
  refine ⟨u, lift_leaf run ?_, ⟨status, rip, rsp, running, mem, ambient, oracle, kept⟩⟩
  intro event member
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp member
  let j : Fin 20 := ⟨i, path_bound q i seen⟩
  have checked : ∀ j : Fin 20, QStreamOf.X86_64.offsets[j.val]! < QStreamOf.X86_64.image.length := by
    decide +kernel
  exact ⟨QStreamOf.X86_64.offsets[i]!, checked j, rfl⟩

end Libp2p.QAcked.X86_64
