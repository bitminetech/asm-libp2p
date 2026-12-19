import Requirements.PeerDownRISCV64Closing
import Proofs.PeerDownRISCV64Returning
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




theorem closePeer (e : Boundary c p s) (h : Live c p s t 41) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p (staged c) s t) (slots : Slots c p t) :
    ∃ a b m z u, CloseRun p c t a b m z u ∧ CloseEntry p c m ∧
      CloseValue p c t a b m u ∧ ABI c p s u ∧ Unchanged c p s u := by
  obtain ⟨a,first,ha,ma,fa,spa,state,req,peer⟩ := unlink e h sp slots
  have dA := unlinkFrame (t:=t) (u:=a) e ma
  have clean := Delta.widen dA Args.unlinkedClean
  have slotsA := cleanSlots (t:=t) (u:=a) e clean slots
  have old := keepOriginal (t:=t) (u:=a) e dA (sourceWords (t:=t) e d)
  have full := (d.widen stagedOwned).chain clean cleanOwned
  by_cases keep : retained c.a.q
  · obtain ⟨b,second,hb,mb,fb,spb,rb,pb,delay⟩ :=
      preserve e ha spa state req peer old keep.1 keep.2
    have oldB : Original c.a (loadWord p b) := by rw [sameRead p mb];exact old
    have slotsB : Slots c p b := (slotsEqual mb slotsA)
    have dB := full.same mb
    obtain ⟨z,third,hz,mz,fz,spz⟩ := retain e hb spb rb pb delay oldB keep
    have dZ := retainFrame (t:=b) (u:=z) e mz
    obtain ⟨u,last,abi,status,final,fu⟩ :=
      finish e hz spz (cleanSlots (t:=b) (u:=z) e dZ slotsB)
    refine ⟨a,b,b,z,u,⟨first,?_,?_,last⟩,fun no => (no keep).elim,
      ⟨by dsimp only [detach];exact ma,mb,?_,?_,status,fu.trans (fz.trans (fb.trans fa))⟩,abi,(dB.chain dZ cleanOwned).same final⟩
    · rw [choice,if_pos keep];exact second
    · rw [if_pos keep];exact ⟨rfl,third⟩
    · rw [if_pos keep]
    · rw [reference,if_pos keep];exact final.trans mz
  · have decline : ∃ b, Segment c.base c.caller a (choice c) b ∧ Live c p s b 64 ∧
      b.mem = a.mem ∧ controls b = controls a ∧ b.regs.get? .x2 = some c.frame ∧ b.regs.get? .x10 = some c.a.state ∧ b.regs.get? .x11 = some c.a.request ∧ b.regs.get? .x12 = some c.a.peer := by
      by_cases off : c.a.q.departure.scoring = 0
      · rw [choice,if_neg keep,if_pos off]
        exact disabled e ha spa state req peer old off
      · rw [choice,if_neg keep,if_neg off]
        exact expired e ha spa state req peer old off (by
          apply Classical.byContradiction
          intro ne
          exact keep ⟨off,ne⟩)
    obtain ⟨b,second,hb,mb,fb,spb,sb,rb,pb⟩ := decline
    have oldB : Original c.a (loadWord p b) := by rw [sameRead p mb];exact old
    have slotsB : Slots c p b := (slotsEqual mb slotsA)
    have dB := full.same mb
    obtain ⟨m,z,third,entry,ports,run,hz,spz,fz,_,mz,slotsZ,d1,d2,mem⟩ :=
      release e hb spb dB sb rb pb slotsB oldB
    obtain ⟨u,last,abi,status,final,fu⟩ := finish e hz spz slotsZ
    refine ⟨a,b,m,z,u,⟨first,second,?_,last⟩,fun _ => ⟨entry,ports⟩,
      ⟨by dsimp only [detach];exact ma,mb,?_,?_,status,fu.trans (fz.trans (fb.trans fa))⟩,abi,((dB.chain d1 (fun _ => Or.inl)).chain d2 cleanOwned).same final⟩
    · rw [if_neg keep];exact ⟨third,run⟩
    · rw [if_neg keep];exact mem
    · rw [reference,if_neg keep];exact final.trans mz


end Libp2p.PeerDown.RISCV64
