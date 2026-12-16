import Proofs.GossipOutReadyRISCV64Restore
import Proofs.GossipOutReadyRISCV64Transfer
import Proofs.GossipOutReadyRISCV64Saved
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem test (e : Boundary c p s) {m : Machine} {n : Word}
    (h : Ready c p s t 18 m) (count : t.regs.get? .x14 = some n) :
    ∃ u, Recorded c (event c.base 18) t u ∧ Ready c p s u (if n = 0 then 47 else 19) m ∧
      u.regs.get? .x12 = t.regs.get? .x12 ∧ u.regs.get? .x14 = some n ∧ u.regs.get? .x11 = t.regs.get? .x11 := by
  let u := go c.base 18 47 t (n = 0)
  obtain ⟨edge,l⟩ := h.live.choose (j:=47) (k:=19) e rfl (n = 0) (branch18 e h.live count)
  refine ⟨u,edge.recorded rfl,⟨l,?_,(go_mem _ _ _ _ _).trans h.mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,go_other,h.sp,count]


theorem done (e : Boundary c p s) {m : Machine} (h : Ready c p s t 18 m)
    (st : Saved c p s m) (count : t.regs.get? .x14 = some 0#64) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = m.mem := by
  obtain ⟨v,r,hv,_,_,_⟩ := test e h count
  have ready : Ready c p s v 47 m := hv
  have link : loadWord p v c.frame = c.caller := by rw [sameRead p ready.mem]; exact st.link
  obtain ⟨u,run,st,pc,sp,ra,z,mem⟩ := restore e ready link
  exact ⟨u,r run,st,pc,sp,ra,z,mem.trans ready.mem⟩

end Libp2p.GossipOutReady.RISCV64
