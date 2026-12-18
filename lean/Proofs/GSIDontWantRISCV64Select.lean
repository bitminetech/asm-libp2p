import Proofs.GSIDontWantRISCV64ReadSender
import Proofs.GSIDontWantRISCV64ReadTag
import Proofs.GSIDontWantRISCV64ReadFlags
import Proofs.GSIDontWantRISCV64ReadStream
import Proofs.GSIDontWantRISCV64ReadMember
import Proofs.GSIDontWantRISCV64ReadPartial
import Proofs.GSIDontWantRISCV64ReadTest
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
theorem prepend {ks : List Block} {k : Block} {P : Machine → Prop}
    (h : Piece c p t u k) (g : ∃ w, Chain c p u w ks ∧ P w) :
    ∃ w, Chain c p t w (k::ks) ∧ P w := by
  obtain ⟨w,tail,res⟩ := g
  exact ⟨w,⟨u,h,tail⟩,res⟩

theorem selectPeer (e : Boundary c p s) (d : Live c p s t 12) (mem : t.mem = m.mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) (st : Delta p c.rest (spills c p s) m) :
    ∃ u, Chain c p t u (gates c cur cell x) ∧
      Live c p s u (if eligible c.q cur x then 36 else 47) ∧ u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  unfold gates eligible
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc⟩ := readSender e d mem sp state input num ix loc (st.same mem)
  by_cases h0 : cur = c.q.sender
  case pos =>
    simp only [ne_eq,show (cur = c.q.sender) = True from propext (iff_true_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩
  simp only [ne_eq,show (cur = c.q.sender) = False from propext (iff_false_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc,addr⟩ := readTag e d mem sp state input num ix loc h
  by_cases h1 : tag x = 1
  case neg =>
    simp only [ne_eq,show (tag x = 1) = False from propext (iff_false_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩
  simp only [ne_eq,show (tag x = 1) = True from propext (iff_true_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc,addr,fl⟩ := readFlags e d mem sp state input num ix loc h addr
  by_cases h2 : caps x = 10
  case neg =>
    simp only [ne_eq,show (caps x = 10) = False from propext (iff_false_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩
  simp only [ne_eq,show (caps x = 10) = True from propext (iff_true_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc,fl⟩ := readStream e d mem sp state input num ix loc h addr fl
  by_cases h3 : x.packet.push.outbound = -1
  case pos =>
    simp only [ne_eq,show (x.packet.push.outbound = -1) = True from propext (iff_true_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩
  simp only [ne_eq,show (x.packet.push.outbound = -1) = False from propext (iff_false_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc,fl,subscribed⟩ := readMember e d mem sp state input num ix loc h fl
  by_cases h4 : GSIDontWant.sub x = 3
  case neg =>
    simp only [ne_eq,show (GSIDontWant.sub x = 3) = False from propext (iff_false_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩
  simp only [ne_eq,show (GSIDontWant.sub x = 3) = True from propext (iff_true_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,sp,state,input,num,ix,loc⟩ := readPartial e d mem sp state input num ix loc (st.same mem) fl subscribed
  rw [ite_not] at d
  exact ⟨u,⟨u,run,rfl⟩,d,mem,sp,state,input,num,ix,loc⟩


end Libp2p.GSIDontWant.RISCV64
