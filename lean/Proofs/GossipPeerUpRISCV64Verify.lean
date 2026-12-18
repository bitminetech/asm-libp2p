import Proofs.GossipPeerUpRISCV64WipeCall
import Proofs.GossipPeerUpRISCV64ResolveCall
import Proofs.GossipPeerUpRISCV64LookupCall
import Proofs.GossipPeerUpRISCV64Finish
import Proofs.GossipPeerUpRISCV64PathSave
import Proofs.GossipPeerUpRISCV64PathPrepare
import Proofs.GossipPeerUpRISCV64PathPlan
import Proofs.GossipPeerUpRISCV64PathSubmit
import Proofs.GossipPeerUpRISCV64PathInspect
import Proofs.GossipPeerUpRISCV64PathResolve
import Proofs.GossipPeerUpRISCV64PathPublish
import Proofs.GossipPeerUpRISCV64AttemptCall
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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


def Done (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
  t.mem = (result c p s).mem ∧ Delta p c.owned s t

theorem verified (e : Boundary c p s) : ∃ t, Run c p s t ∧ Done c p s t ∧ Correct c.q := by
  obtain ⟨a,save,h1,x1⟩ := stepSave e
  obtain ⟨b,lookup,l1,m1,d1,sp1⟩ := lookupCall e h1 x1
  obtain ⟨d,prep,h2,x2⟩ := stepPrepare e l1 m1 d1 sp1
  obtain ⟨f,wipe,l2,m2,d2,sp2⟩ := wipeCall e h2 x2
  obtain ⟨g,plan,l3,m3,sp3,ptr⟩ := stepPlan e l2 m2 d2 sp2
  obtain ⟨j,submit,h4,x4⟩ := stepSubmit e l3 m3 sp3 ptr
  obtain ⟨k,attempt,l5,m5,prev,sp5,value,ok⟩ := attemptCall e (d2.same m2.symm) h4 x4
  obtain ⟨r,inspect,l6,m6,sp6⟩ := stepInspect e value l5 m5 sp5
  change Live c p s r (if opened c.q = 0 then 62 else 53) at l6
  by_cases z : opened c.q = 0
  · rw [if_pos z] at l6
    obtain ⟨u,done,st,pc,stack,lr,code,eq,safe⟩ := finish e l6 sp6 (prev.same m6)
    refine ⟨u,?_,⟨st,pc,stack,lr,code,?_,safe⟩,ok⟩
    · unfold Run route
      rw [if_pos z]
      exact ⟨a,save,b,lookup,d,prep,f,wipe,g,plan,j,submit,k,attempt,r,inspect,u,done,rfl⟩
    · simp only [result,reference,if_pos z]
      exact eq.trans m6
  · rw [if_neg z] at l6
    obtain ⟨v,res,h7,x7⟩ := stepResolve e l6 m6 (prev.same m6) sp6
    obtain ⟨w,resolve,l8,m8,d8,sp8⟩ := resolveCall e z prev value h7 x7
    obtain ⟨y,publish,l9,m9,sp9⟩ := stepPublish e l8 m8 d8 sp8
    have d9 := Delta.set e (d8.same m8.symm) (peerWrite e 80 (by decide) (by decide))
      (fun _ ha => .inr (.inl (peerPart e 80 (by decide) ha))) (indexOf c.q)
    obtain ⟨u,done,st,pc,stack,lr,code,eq,safe⟩ := finish e l9 sp9 (d9.same m9)
    refine ⟨u,?_,⟨st,pc,stack,lr,code,?_,safe⟩,ok⟩
    · unfold Run route
      rw [if_neg z]
      exact ⟨a,save,b,lookup,d,prep,f,wipe,g,plan,j,submit,k,attempt,r,inspect,
        v,res,w,resolve,y,publish,u,done,rfl⟩
    · simp only [result,reference,if_neg z]
      exact eq.trans m9

end Libp2p.GossipPeerUp.RISCV64
