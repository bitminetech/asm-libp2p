import Requirements.PeerDownRISCV64Publication
import Proofs.PeerDownRISCV64Close
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem notify (e : Boundary c p s) (h : Live c p s t 9) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p (early c) s t) (slots : Slots c p t) :
    ∃ m r a v w u, PublishRun p c t m r a v w u ∧
      PublishEntry p c m w ∧ PublishValue p c t m r a v w u ∧
      Live c p s u 41 ∧ u.regs.get? .x2 = some c.frame ∧ Slots c p u ∧ Delta p (staged c) s u := by
  obtain ⟨m,r,pre,entry,ports,mem,run,hr,spr,fr,status,mr,slr,dr,count⟩ :=
    action e h sp d slots
  by_cases fit : ShellEvent.Fits c.a.q.action
  · rw [ShellEvent.status,if_pos fit] at status
    obtain ⟨a,first,ha,ma,fa,spa⟩ := accepted e hr spr status
    have da : Delta p (staged c) s a := dr.same ma
    have ca : loadWord p a (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) := by
      rw [sameRead p ma];exact count fit
    obtain ⟨v,w,u,second,third,jobEntry,jobPorts,mw,copy,mv,desc,job,ok,viewEq,sent,hu,spu,fu,slu,du⟩ :=
      emit e ha spa da (slotsEqual ma slr) fit ca
    refine ⟨m,r,a,v,w,u,⟨pre,run,?_⟩,⟨entry,ports,fun _ => ⟨jobEntry,jobPorts⟩⟩,
      ⟨mem,?_,mr,fu.trans (fa.trans fr),?_⟩,hu,spu,slu,du⟩
    · rw [if_pos fit];exact ⟨first,second,third,copy⟩
    · rw [ShellEvent.status,if_pos fit];exact status
    · rw [if_pos fit]
      exact ⟨by rw [disconnected,if_pos fit],count fit,ma,mv,mw,desc,job,ok,viewEq,sent⟩
  · rw [ShellEvent.status,if_neg fit] at status
    obtain ⟨u,skip,hu,mu,fu,spu⟩ := skipped e hr spr status
    refine ⟨m,r,u,u,u,u,⟨pre,run,?_⟩,⟨entry,ports,fun yes => (fit yes).elim⟩,
      ⟨mem,?_,mr,fu.trans fr,?_⟩,hu,spu,(slotsEqual mu slr),dr.same mu⟩
    · rw [if_neg fit];exact ⟨skip,rfl,rfl,rfl⟩
    · rw [ShellEvent.status,if_neg fit];exact status
    · rw [if_neg fit];exact ⟨by rw [disconnected,if_neg fit],mu⟩


end Libp2p.PeerDown.RISCV64
