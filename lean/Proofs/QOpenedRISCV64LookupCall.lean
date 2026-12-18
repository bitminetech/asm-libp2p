import Proofs.StreamRISCV64Equal
import Proofs.QOpenedRISCV64Stages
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


local instance searchPlace : Stream.RISCV64.Placement := streamPlacement

theorem lookupCall (e : Boundary c p s) (nz : c.q.tag ≠ 0) (h : Stable p s t) (args : lookupArgs c p s t) :
    ∃ u, Piece c p t u .lookup ∧ Live c p s u 16 ∧ Searched c p s u ∧
      u.regs.get? .x2 = some c.frame := by
  have entry := e.lookupEntry nz t h args
  have mem := args.2.2
  have key : c.lookup.initialWord p t = c.q.tag := by
    change loadWord p t (c.frame+56) = _
    rw [sameRead p mem]
    exact latest e (saved c p s) (stackWrite 56 (by decide) (by decide)) c.q.tag
  have data : ∀ j, j < c.q.streams.count → loadWord p t (c.state+word (c.q.streams.start+j*368)) =
      c.q.headers (c.q.streams.start+j*368) := by
    intro j hj
    have g := e.valid.streams.inState
    unfold Stream.stride at g
    rw [sameRead p mem]
    exact (laterState e (lookupLater e) _ (by omega)).trans (e.inputs.headers _ hj)
  have value : Stream.RISCV64.result c.lookup p t = localSlot c.q := by
    unfold Stream.RISCV64.result
    rw [key]
    exact localSlotRead (fun i => loadWord p t (c.state+word i)) data
  obtain ⟨u,run,stable,pc,_,sp,_,out,away⟩ := Stream.RISCV64.traced_execution entry
  have frame : Stable p t u := ⟨fun r hr => stable.registers r (by cases r <;> first | rfl | contradiction),
    stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  have f : Searched c p s u := by
    rw [Searched,if_neg nz]
    refine ⟨out.trans value,?_⟩
    intro a ha
    rw [away a ha,mem]
  exact ⟨u,⟨entry,key,data,run.serial⟩,nextLive e (h.trans frame) (lookupRest e f) pc,f,sp⟩

end Libp2p.QOpened.RISCV64
