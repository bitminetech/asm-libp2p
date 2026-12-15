import Proofs.QFinNotifyRISCV64Equal
import Proofs.QFinRISCV64Found
noncomputable section
namespace Libp2p.QFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem composed (h : hit c.q) (m : t.mem = s.mem) :
    (QFinNotify.RISCV64.result c.notify p t).mem = (result c p s).mem := by
  rw [result,reference,selection,if_pos h,if_neg (nonzero h),← recordEq]
  change (StreamRemoteFin.reference (QFinNotify.RISCV64.storeWord p) c.slot c.actions (fin c.q) t).mem =
    (StreamRemoteFin.reference (QFinNotify.RISCV64.storeWord p) c.slot c.actions (fin c.q) s).mem
  unfold StreamRemoteFin.reference StreamRemoteFin.appendEOF
  repeat' split
  all_goals repeat' apply QFinNotify.RISCV64.storeEq
  all_goals exact m

theorem footprint (e : Boundary c p s) : Footprint c p s (result c p s) := by
  by_cases h : hit c.q
  · obtain ⟨v,_,ready⟩ := found e h.1 h.2.1 h.2.2.1 h.2.2.2
    have safe := QFinNotify.RISCV64.footprint (e.notify h v ready)
    intro a disjoint
    have same := safe a (fun x hx => disjoint x ⟨h,hx⟩)
    rw [composed h ready.2.1,ready.2.1] at same
    exact same
  simp [Footprint,result,reference,selection,h]

theorem bound (c : Call) : (events c).length ≤ 60 := by
  have pre : (visits c).length ≤ 23 := by
    unfold visits route
    repeat' split
    all_goals simp
  have post := QFinNotify.RISCV64.bound c.notify
  rw [events,List.length_append]
  split
  · omega
  simp; omega

theorem safe (c : Call) : Safe c := by
  intro o ho a n data
  rw [events,List.mem_append] at ho
  rcases ho with ho|ho
  · unfold visits route at ho
    repeat' split at ho
    all_goals
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ho
      repeat' (apply Or.elim ho <;> clear ho <;> intro ho)
      all_goals subst o; simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data; simp_all [Call.readable]
  split at ho
  · exact .inr (.inr ⟨by assumption,QFinNotify.RISCV64.safe c.notify o ho a n data⟩)
  contradiction

end Libp2p.QFin.RISCV64
