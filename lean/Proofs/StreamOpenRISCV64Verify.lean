import Proofs.StreamOpenRISCV64PathPropose
import Proofs.StreamOpenRISCV64PathCheckProposal
import Proofs.StreamOpenRISCV64PathSuccess
import Proofs.StreamOpenRISCV64Greet
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


theorem propose (e : Boundary c p s) (ok : ready c.q) (d : Live c p s t 48)
    (mem : t.mem = (offerMem c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) (key : loadWord p t (c.frame+48) = slot c.q) :
    ∃ u, Chain c p t u (proposalRoute c) ∧ Done c p s u ∧ StreamPropose.Correct c.q.offer := by
  obtain ⟨v,part,sv,args⟩ := stepPropose e d mem st sp
  obtain ⟨w,run,stable,pc,stack,status,delta,eq,right⟩ := callOffer e ok sv args
  have before : Delta p c.rest (spills c p s) v := st.same (args.2.trans mem.symm)
  have st2 := before.chain delta (fun _ h => .inr h)
  have back : Live c p s w 51 := ⟨stable,keepImage e (ownedChange e st2) (fun _ h => h),pc⟩
  obtain ⟨x,branch,d2,m2,sp2⟩ := stepCheckProposal e back eq stack status
  have final := st2.same (m2.trans eq.symm)
  have key2 : loadWord p x (c.frame+48) = slot c.q := by
    rw [sameRead p (m2.trans eq.symm),storedSlot e delta,sameRead p (args.2.trans mem.symm)]
    exact key
  change Live c p s x (if StreamPropose.status c.q.offer ≠ 0 then 54 else 52) at d2
  unfold proposalRoute
  by_cases bad : StreamPropose.status c.q.offer ≠ 0
  · rw [if_pos bad] at d2 ⊢
    have lose : x.mem = (abandoned c p s).mem := by
      rw [abandoned,if_neg (not_not_intro ok.2),m2]
    obtain ⟨y,path,done⟩ := dispose e ⟨ok.1,.inr bad⟩ d2 lose final sp2 key2
    exact ⟨y,⟨v,part,w,run,x,branch,path⟩,done,right⟩
  · rw [if_neg bad] at d2 ⊢
    obtain ⟨y,g,d3,m3,sp3,id⟩ := stepSuccess e key2 d2 m2 sp2
    obtain ⟨z,f,abi,pc3,stack3,lr,code,outEq,foot⟩ :=
      finish e d3 sp3 (final.same (m3.trans m2.symm)) (slot c.q) id
    have mods : Matches c p s z := outEq.trans ((storeEq m3 _ _ p).trans
      (congrArg (fun a : Machine => a.mem) (accepted p s ok (Classical.byContradiction bad))))
    exact ⟨z,⟨v,part,w,run,x,branch,y,g,z,f,rfl⟩,⟨abi,pc3,stack3,lr,code,mods,foot⟩,right⟩

theorem selectedRun (e : Boundary c p s) (nz : slot c.q ≠ 0) (d : Live c p s t 27)
    (mem : t.mem = (allocated c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) (id : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, Chain c p t u (selectedRoute c) ∧ Done c p s u ∧
      StreamMsOut.Correct (hello c.q) ∧ (ready c.q → StreamPropose.Correct c.q.offer) := by
  obtain ⟨x,start,d1,m1,h,sp1,key,right⟩ := greet e nz d mem st sp id
  unfold selectedRoute
  by_cases bad : StreamMsOut.status (hello c.q) ≠ 0
  · rw [if_pos bad] at d1 ⊢
    have lose : x.mem = (abandoned c p s).mem := by rw [abandoned,if_pos bad,m1]
    obtain ⟨y,path,done⟩ := dispose e ⟨nz,.inl bad⟩ d1 lose h sp1 key
    exact ⟨y,join start path,done,right,fun ok => False.elim (bad ok.2)⟩
  · rw [if_neg bad] at d1 ⊢
    obtain ⟨y,path,done,complete⟩ := propose e ⟨nz,Classical.byContradiction bad⟩ d1 m1 h sp1 key
    exact ⟨y,join start path,done,right,fun _ => complete⟩

theorem verified (e : Boundary c p s) : ∃ t, Run c p s t ∧ Done c p s t ∧ Correct c.q := by
  obtain ⟨x,path,d,mem,st,sp,val,alloc⟩ := allocateSlot e
  unfold Run route
  by_cases empty : slot c.q = 0
  · rw [if_pos empty] at d ⊢
    obtain ⟨t,tail,done,free⟩ := noSlot e empty d mem st sp
    exact ⟨t,join path tail,done,correct alloc (fun h => False.elim (h empty))
      (fun h => False.elim (h.1 empty)) (fun _ => free)⟩
  · rw [if_neg empty] at d ⊢
    obtain ⟨t,tail,done,first,second⟩ := selectedRun e empty d mem st sp val
    exact ⟨t,join path tail,done,correct alloc (fun _ => first) second (fun h => False.elim (empty h))⟩

end Libp2p.StreamOpen.RISCV64
