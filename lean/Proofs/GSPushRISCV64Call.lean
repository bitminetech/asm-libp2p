import Proofs.GSPushRISCV64Attach
import Proofs.GSPushRISCV64Release
import Proofs.GSPushRISCV64Finish
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by

  obtain ⟨w,front,h,select⟩ := checkGates e
  by_cases ok : accept c.q
  · rw [if_pos ok] at h
    obtain ⟨u,rd,hu,chunk⟩ := chunkData e ok h (select ok)
    obtain ⟨v,link,hv,filled⟩ := chooseLink e hu chunk
    obtain ⟨y,write,live,sp,zero,mem⟩ := attach e ok hv filled
    obtain ⟨lr,foot⟩ := commit e ok
    have eq : loadWord p y = loadWord p (complete c p s) := HeapFree.RISCV64.sameRead p mem
    obtain ⟨z,last,stable,ret,stack,ra,status,m⟩ := finish e live sp zero (by rw [eq]; exact lr)
    refine ⟨z,⟨y,y,?_,by rw [if_pos ok],last⟩,stable,ret,stack,ra,status,?_,?_⟩
    · rw [before,if_pos ok]
      exact front.append ((rd.append link).append write)
    · rw [result,reference,if_pos ok]
      exact m.trans mem
    intro a out
    rw [m,mem]
    exact foot a out
  rw [if_neg ok] at h
  obtain ⟨x,first,hx⟩ := release e h
  have bd := boundary e hx
  obtain ⟨y,heap,st,pc,sp,_,zero,mem⟩ := HeapFree.RISCV64.verified bd
  obtain ⟨l,link,eq,foot⟩ := resume ok e hx st pc mem
  obtain ⟨z,last,stable,ret,stack,ra,status,m⟩ := finish e l sp zero link
  refine ⟨z,⟨x,y,?_,?_,last⟩,stable,ret,stack,ra,status,m.trans eq,?_⟩
  · rw [before,if_neg ok]; exact front.append first
  · rw [if_neg ok]; exact ⟨bd,heap⟩
  intro a out
  rw [m]
  exact foot a out

theorem bound (run : Run c p s t) : (events c).length ≤ 980 := by
  have small : (before c).length ≤ 41 := by
    unfold before gates appendTrace
    (repeat' split) <;> simp [tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,emptyPhase,fullPhase,
      attachPhase,releasePhase]
  simp only [events,List.length_append,show (afterCall c).length = 3 from rfl]
  by_cases ok : accept c.q
  · rw [if_pos ok,List.length_nil]; omega
  obtain ⟨_,_,_,h,_⟩ := run
  rw [if_neg ok] at h ⊢
  have lim := HeapFree.RISCV64.bound h.1
  omega
end Libp2p.GSPush.RISCV64
