import Proofs.StreamOpenRISCV64PathSend
import Proofs.StreamOpenRISCV64PathCheckHeader
import Proofs.StreamOpenRISCV64Dispose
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


theorem storedSlot (e : Boundary c p s) (h : Delta p c.edits t u) :
    loadWord p u (c.frame+48) = loadWord p t (c.frame+48) :=
  Delta.read e h (fun _ g => .inr g)
    (fun _ a => .inl (framePart e (i:=48) (by decide) a))
    (fun _ a => e.reserved _ (framePart e (i:=48) (by decide) a))

theorem greetingReady (e : Boundary c p s) (nz : slot c.q ≠ 0)
    (st : Delta p c.rest (spills c p s) (allocated c p s)) :
    Delta p c.rest (spills c p s) (greetMem c p s) ∧
    loadWord p (greetMem c p s) (c.frame+48) = slot c.q := by
  have a0 := packet e st 48 (by decide) (by decide) (by decide) (slot c.q)
  have c0 := Delta.refl p c.edits (selected c p s)
  have c1 := Delta.set e c0 (slotWrite e nz 24 (by decide) (by decide))
    (fun _ h => .inl (slotPart e nz 24 (by decide) h)) 3
  have c2 := Delta.set e c1 (slotWrite e nz 352 (by decide) (by decide))
    (fun _ h => .inl (slotPart e nz 352 (by decide) h)) c.q.target
  have c3 := Delta.set e c2 (slotWrite e nz 48 (by decide) (by decide))
    (fun _ h => .inl (slotPart e nz 48 (by decide) h)) c.q.tag
  have c4 := Delta.set e c3 (slotWrite e nz 288 (by decide) (by decide))
    (fun _ h => .inl (slotPart e nz 288 (by decide) h)) c.q.list
  have c5 := Delta.set e c4 (slotWrite e nz 296 (by decide) (by decide))
    (fun _ h => .inl (slotPart e nz 296 (by decide) h)) c.q.count
  have saved := a0.chain c5 (fun _ h => .inr h)
  refine ⟨packet e saved 56 (by decide) (by decide) (by decide) 19,?_⟩
  exact (readLater e (configure (storeWord p) c.state c.q (selected c p s)) 48 56
    (by decide) (by decide) (stackWrite 56 (by decide) (by decide)) 19).trans
    ((storedSlot e c5).trans (latest e (allocated c p s) (stackWrite 48 (by decide) (by decide)) (slot c.q)))

theorem greet (e : Boundary c p s) (nz : slot c.q ≠ 0) (d : Live c p s t 27)
    (mem : t.mem = (allocated c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) (id : t.regs.get? .x13 = some (slot c.q)) :
    ∃ x, Chain c p t x [.code (configurePath c),.code (sendPath c),.greet,.code (checkHeaderPath c)] ∧
      Live c p s x (if StreamMsOut.status (hello c.q) ≠ 0 then 54 else 48) ∧
      x.mem = (offerMem c p s).mem ∧ Delta p c.rest (spills c p s) x ∧
      x.regs.get? .x2 = some c.frame ∧ loadWord p x (c.frame+48) = slot c.q ∧ StreamMsOut.Correct (hello c.q) := by
  have base := st.same mem.symm
  obtain ⟨gr,key⟩ := greetingReady e nz base
  obtain ⟨u,prep,h,m,spU,ptrU,row,argU⟩ := stepConfigure e nz d mem st sp id
  have conf := (configuredDelta e nz base).same m
  obtain ⟨v,part,sv,args⟩ := stepSend e nz h m conf spU ptrU row argU
  obtain ⟨w,run,stable,pc,stack,ok,delta,eq,right⟩ := callGreet e nz sv args
  have before : Delta p c.rest (spills c p s) v := gr.same args.2.2
  have st2 := before.chain delta (fun _ h => .inr h)
  have back : Live c p s w 47 := ⟨stable,keepImage e (ownedChange e st2) (fun _ h => h),pc⟩
  obtain ⟨x,branch,d2,m2,sp2⟩ := stepCheckHeader e back eq stack ok
  refine ⟨x,⟨u,prep,v,part,w,run,x,branch,rfl⟩,d2,m2,st2.same (m2.trans eq.symm),sp2,?_,right⟩
  rw [sameRead p (m2.trans eq.symm),storedSlot e delta,sameRead p args.2.2]
  exact key

end Libp2p.StreamOpen.RISCV64
