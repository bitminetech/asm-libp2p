import Proofs.OnPartialSendRISCV64Peer
import Proofs.OnPartialSendRISCV64Start
import Proofs.OnPartialSendRISCV64Check
import Proofs.OnPartialSendRISCV64Flags
import Proofs.OnPartialSendRISCV64Cache
import Proofs.OnPartialSendRISCV64Route
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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
    ∃ v rs, Run c p s v rs ∧ Done c p s v := by
  change Completes c p s s (route c)
  have early {t : Machine} (d : Live c p s t 60) (mem : t.mem = (spills c p s).mem)
      (sp : t.regs.get? .x2 = some c.frame) (no : ¬approved c.q) : Completes c p s t (finish c) :=
    unchanged e d sp ((Delta.refl _ _ _).same mem) (by rw [selection,if_neg no])
  obtain ⟨a,pa,da,ma,g₁,p₁,i₁⟩ := start e
  unfold route
  refine beforeCode pa ?_
  by_cases disabled : c.q.enabled = 0
  · rw [if_pos disabled]
    rw [if_pos (show c.q.enabled = 0#64 from disabled)] at da
    exact early da ma g₁ (fun h => h.1 disabled)
  rw [if_neg disabled]
  rw [if_neg (show c.q.enabled ≠ 0#64 from disabled)] at da
  obtain ⟨b,pb,db,mb,g₂,p₂,i₂,hh,ix⟩ := lookupPeer e da ma g₁ p₁ i₁
  unfold validate
  refine beforeCode pb ?_
  by_cases range : index c.q < c.q.peers.count
  case neg =>
    rw [if_neg range]
    rw [if_pos (Nat.le_of_not_gt range)] at db
    exact early db mb g₂ (fun h => range (((connectedIff e.valid).mp h.2.1).1))
  rw [if_pos range]
  rw [if_neg (Nat.not_le_of_gt range)] at db
  obtain ⟨d,pd,dd,md,g₃,p₃,i₃,ix₃,slot,ap⟩ := checkPeer e db mb g₂ p₂ i₂ hh ix range
  unfold checked
  refine beforeCode pd ?_
  by_cases alive : c.q.header (row c.q) = expected c.q
  case neg =>
    have gone : ¬connected c.q := fun h => alive (((connectedIff e.valid).mp h).2)
    rw [if_neg gone]
    rw [if_pos alive] at dd
    exact early dd md g₃ (fun h => gone h.2.1)
  have good := (connectedIff e.valid).mpr ⟨range,alive⟩
  rw [if_pos good]
  rw [if_neg (show ¬(c.q.header (row c.q) ≠ expected c.q) from fun h => h alive)] at dd
  obtain ⟨v,pv,dv,mv,g₄,p₄,i₄,ix₄,sl⟩ := flags e dd md g₃ p₃ i₃ ix₃ slot ap range
  unfold negotiatedPath
  refine beforeCode pv ?_
  by_cases off : c.q.flags &&& 64 = 0#64
  · have no : ¬negotiated c.q := fun h => h off
    rw [if_neg no]
    rw [if_pos off] at dv
    exact early dv mv g₄ (fun h => no h.2.2)
  have ok : approved c.q := ⟨disabled,good,off⟩
  rw [if_pos ok.2.2]
  rw [if_neg off] at dv
  obtain ⟨w,pw,dw,mw,g₅,p₅,i₅⟩ := cache e dv mv g₄ p₄ i₄ ix₄ sl
  unfold eligible
  refine beforeCode pw ?_
  by_cases zero : msg c.q = 0
  · rw [if_pos zero]
    rw [if_pos (show msg c.q = 0#64 from zero)] at dw
    exact fallbackRun e ok (fun h => h.1 zero) dw (by rw [ready,if_pos zero,mw]) g₅
  rw [if_neg zero]
  rw [if_neg (show msg c.q ≠ 0#64 from zero)] at dw
  exact searchedRun e ok zero dw mw g₅ p₅ i₅

end Libp2p.OnPartialSend.RISCV64
