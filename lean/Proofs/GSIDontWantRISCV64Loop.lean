import Proofs.GSIDontWantRISCV64Send
import Proofs.GSIDontWantRISCV64Reload
import Proofs.GSIDontWantRISCV64Advance
import Proofs.GSIDontWantRISCV64Select
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem append {ks js : List Block} {v : Machine}
    (h : Chain c p t u ks) (g : Chain c p u v js) :
    Chain c p t v (ks ++ js) := by
  induction ks generalizing t with
  | nil => rw [Chain] at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨y,piece,tail⟩ := h
    exact ⟨y,piece,ih tail⟩

theorem deliver (e : Boundary c p s) (d : Live c p s t (if eligible c.q cur x then 36 else 47))
    (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some (word n)) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) (st : Delta p c.rest (spills c p s) m) :
    ∃ u, Chain c p t u (delivery c cur cell x) ∧ Live c p s u 47 ∧
      Delta p c.rest (spills c p s) u ∧ u.mem = (next c p cur n cell x m).mem ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (word n) ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  by_cases yes : eligible c.q cur x
  · rw [if_pos yes] at d
    obtain ⟨v,w,send,child,d,sp,st,fx,res⟩ := transmit e d mem sp state input num ix loc (st.same mem) h yes
    obtain ⟨u,last,d,mem,regs⟩ := reload e d sp st fx
    rw [delivery,if_pos yes,next,if_pos yes]
    exact ⟨u,⟨v,send,w,child,u,last,rfl⟩,d,st.same mem,mem.trans res,regs⟩
  · rw [if_neg yes] at d
    rw [delivery,if_neg yes,next,if_neg yes]
    exact ⟨t,rfl,d,st.same mem,mem,sp,state,input,num,ix,loc⟩

theorem loop (e : Boundary c p s) (xs : List Entry) (d : Live c p s t 11) (mem : t.mem = m.mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some (word xs.length)) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (st : Delta p c.rest (spills c p s) t)
    (rows : RowsAt c p s cur cell xs m) (size : xs.length ≤ 65535) :
    ∃ u, Chain c p t u (scan c cur cell xs) ∧ Live c p s u 52 ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u ∧ u.mem = (reference (submit c p) c.q cur cell xs m).mem := by
  induction xs generalizing t m cur cell with
  | nil =>
    obtain ⟨v,run,d,vm,sp,_⟩ := readTest e d mem sp state input num ix loc
    rw [if_pos (by rfl)] at d
    exact ⟨v,⟨v,run,rfl⟩,d,sp,st.same (vm.trans mem.symm),vm⟩
  | cons x xs ih =>
    have nz : word (x::xs).length ≠ 0#64 := by simp only [word,List.length_cons] at *; bv_omega
    have dec : word (x::xs).length - 1 = word xs.length := by
      rw [List.length_cons,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    have base := st.same mem.symm
    obtain ⟨v,test,d,mem,sp,state,input,num,ix,loc⟩ := readTest e d mem sp state input num ix loc
    rw [if_neg nz] at d
    obtain ⟨row,tail⟩ := rows
    obtain ⟨w,g,d,mem,sp,state,input,num,ix,loc⟩ := selectPeer e d mem sp state input num ix loc row base
    obtain ⟨y,run,d,st,memory,sp,state,input,num,ix,loc⟩ := deliver e d mem sp state input num ix loc row base
    obtain ⟨z,adv,d,mem,sp,state,input,num,ix,loc⟩ := advance e d memory sp state input num ix loc st
    obtain ⟨u,body,d,sp,st,out⟩ := ih d mem sp state input (num.trans (congrArg some dec)) ix loc
      (st.same (mem.trans memory.symm)) tail (by simp only [List.length_cons] at size; omega)
    rw [scan]
    exact ⟨u,⟨v,test,append (append g run) ⟨z,adv,body⟩⟩,d,sp,st,out⟩

end Libp2p.GSIDontWant.RISCV64
