import Proofs.ChunkTakeRISCV64Loop
import Proofs.ChunkTakeRISCV64Release
import Proofs.ChunkTakeRISCV64Resume
import Proofs.ChunkTakeRISCV64Finish
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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


theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by


  obtain ⟨v,init,hv⟩ := runCopy e
  obtain ⟨w,write,h⟩ := commit e hv
  have front := init.append write
  by_cases ok : complete c.q
  · rw [if_pos ok] at h
    obtain ⟨x,first,hx⟩ := release e h
    have bd := boundary e hx
    obtain ⟨y,heap,st,pc,sp,_,zero,mem⟩ := HeapFree.RISCV64.verified bd
    obtain ⟨l,link,eq,foot⟩ := resume ok e hx st pc mem
    obtain ⟨z,last,stable,ret,stack,ra,status,m⟩ := finish e l sp zero link
    have yes : ¬¬complete c.q := fun no => no ok
    refine ⟨z,⟨x,y,?_,?_,last⟩,stable,ret,stack,ra,status,m.trans eq,?_⟩
    · rw [before,if_neg yes]; exact front.append first
    · rw [if_neg yes]; exact ⟨bd,heap⟩
    intro a out
    rw [m]
    exact foot a out
  rw [if_neg ok] at h
  obtain ⟨y,path,live,sp,zero,mem⟩ := shortRun e h
  have eq := sameRead p mem
  obtain ⟨z,last,stable,ret,stack,ra,status,m⟩ := finish e live sp zero (by rw [eq]; exact updatedLink e)
  refine ⟨z,⟨y,y,?_,by rw [if_pos ok],last⟩,stable,ret,stack,ra,status,?_,?_⟩
  · rw [before,if_pos ok]; exact front.append path
  · rw [result]; simp only [reference,if_neg ok]; exact m.trans mem
  intro a out
  rw [m,mem]
  exact ((updatedDelta e).widen (within e)) a out

theorem bound (run : Run c p s t) : (events c).length ≤ 980 + 8*(count c.q).toNat := by
  have size (x y : Word) (n : Nat) : (payloadTrace (copyStep c) x y n).length = 7*n := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
      rw [payloadTrace,List.length_append,ih,show (copyStep c x y).length = 7 from rfl]
      omega
  have small : (before c).length ≤ 32+7*(count c.q).toNat := by
    unfold before
    (repeat' split) <;> simp only [List.length_append,size] <;>
      simp [initial,clamp,prepareCopy,book,commitHead,partialHead,removeHead,clearTail,releasePhase] <;> omega
  simp only [events,List.length_append,show (afterCall c).length = 3 from rfl]
  by_cases ok : ¬complete c.q
  · rw [if_pos ok,List.length_nil]; omega
  obtain ⟨_,_,_,h,_⟩ := run
  rw [if_neg ok] at h ⊢
  have lim := HeapFree.RISCV64.bound h.1
  omega

end Libp2p.ChunkTake.RISCV64
