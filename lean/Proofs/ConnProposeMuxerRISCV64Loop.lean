import Proofs.ConnProposeMuxerRISCV64Step

noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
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
  live : Live c p s t 28
  mem : t.mem = m.mem
  diff : Delta p c.owned s m

theorem copyLoop (e : Boundary c p s) (f : fits c.q) {m : Machine} {i : Nat}
    (h : Loop c p s t m i) (n : Nat) (bound : i+n = 34) :
    ∃ u, Segment c.base c.caller t (copying c i n) u ∧
      Copied c p s u (emit (writeByte p) c.dst c.q i m n) := by
  induction n generalizing i t m with
  | zero =>
    have eq : i = 34 := bound
    subst i
    have ex := branch19 e h.live h.idx h.len
    simp only [if_pos rfl] at ex
    obtain ⟨edge,live⟩ := h.live.taken (j := 28) e ex
    exact ⟨_,Edge.recorded edge rfl (.done _),live,h.mem,h.diff⟩
  | succ n ih =>
    obtain ⟨u,start,next⟩ := step e f h (by omega)
    obtain ⟨v,rest,done⟩ := ih next (by omega)
    exact ⟨v,start.append rest,done⟩

end Libp2p.ConnProposeMuxer.RISCV64
