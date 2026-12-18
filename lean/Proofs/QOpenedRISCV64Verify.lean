import Proofs.QOpenedRISCV64Inbound
import Proofs.QOpenedRISCV64PathSave
import Proofs.QOpenedRISCV64Local
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


theorem verified (e : Boundary c p s) : ∃ t, Run c p s t ∧ Done c p s t ∧ Correct c.q := by
  obtain ⟨a,save,l,m,sp,state,req,tag⟩ := stepSave e
  have all : Completes c p s s (route c) := by
    unfold route
    apply code save
    by_cases empty : c.q.tag = 0
    · rw [if_pos empty]
      rw [if_pos (show c.q.tag = 0#64 from empty)] at l
      exact remoteComplete e empty l m sp state req
    rw [if_neg empty]
    rw [if_neg (show c.q.tag ≠ 0#64 from empty)] at l
    exact localComplete e empty l m sp state tag
  obtain ⟨t,path,ok⟩ := all
  exact ⟨t,path,ok,correct e.valid⟩

end Libp2p.QOpened.RISCV64
