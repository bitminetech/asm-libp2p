import Proofs.ConnOutRISCV64Step

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open MsPut.RISCV64 (writeByte)

structure Copied (c : Call) (p : Mapping) (s t m : Machine) : Prop where
  live : Live c p s t 25
  mem : t.mem = m.mem
  diff : Delta p (edits c) (stage c p s) m
  sp : t.regs.get? .x2 = some c.frameBase
  code : t.regs.get? .x10 = some (status c.q)

theorem copyLoop (e : Boundary c p s) (f : fits c.q) {m : Machine} {i : Nat}
    (h : Loop c p s t m i) (n : Nat) (bound : i+n = c.q.message.total) :
    ∃ u, Segment c.base c.caller t (copying c i n) u ∧
      Copied c p s u (emit (writeByte p) (dest c.conn c.q) c.q i m n) := by
  induction n generalizing i t m with
  | zero =>
    have eq : i = c.q.message.total := bound
    subst i
    have ex := branch18 e h.live h.idx h.len
    simp only [if_pos rfl] at ex
    obtain ⟨edge,live⟩ := h.live.taken (j := 25) e ex
    exact ⟨_,Edge.recorded edge rfl (.done _),live,h.mem,h.diff,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans h.sp,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans h.code⟩
  | succ n ih =>
    obtain ⟨u,start,next⟩ := step e f h (by omega)
    obtain ⟨v,rest,done⟩ := ih next (by omega)
    exact ⟨v,start.append rest,done⟩

theorem fill (e : Boundary c p s) (h : Resume c p s t 10) :
    ∃ u, Segment c.base c.caller t
      ([event c.base 10] ++ (if fits c.q then prepare c ++ copying c 0 c.q.message.total else [])) u ∧
      Copied c p s u (expected c p s) := by
  have ex := branch10 e h.live h.code
  by_cases f : fits c.q
  · simp only [success e.valid f,ne_eq,not_true_eq_false,if_false] at ex
    obtain ⟨edge,live⟩ := h.live.fall (j := 11) e rfl ex
    have r : Resume c p s (proceed c.base 10 t) 11 :=
      ⟨live,h.mem,(proceeded _ _ _ _ (by decide) (by decide)).trans h.sp,
        (proceeded _ _ _ _ (by decide) (by decide)).trans h.code⟩
    obtain ⟨u,first,next⟩ := ready e f r
    obtain ⟨v,rest,done⟩ := copyLoop e f next _ (Nat.zero_add _)
    rw [if_pos f,expected,reference,reserved e.valid f,(size e.valid).1]
    exact ⟨v,Edge.recorded edge rfl (first.append rest),done⟩
  simp [full e.valid f] at ex
  obtain ⟨edge,live⟩ := h.live.taken (j := 25) e ex
  have eq : expected c p s = booked c p s := by
    rw [expected,reference,booked,book,rejected e.valid f]
  rw [eq,if_neg f]
  exact ⟨_,Edge.recorded edge rfl (.done _),live,h.mem,altered e,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans h.sp,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans h.code⟩

end Libp2p.ConnOut.RISCV64
