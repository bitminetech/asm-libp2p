import Requirements.ScoreInvalidRISCV64Equal
import Proofs.ScoreInvalidRISCV64Deterministic
import Proofs.ScoreInvalidRISCV64Disabled
import Proofs.ScoreInvalidRISCV64Empty
import Proofs.ScoreInvalidRISCV64Absent
import Proofs.ScoreInvalidRISCV64Found
import Proofs.ScoreInvalidRISCV64Branch
import Proofs.ObservedRISCV64
import Proofs.ScoreInvalidReference
import Proofs.KeepOutboundRISCV64CellOps
import Proofs.SlotRISCV64Steps
noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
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

theorem safe (c : Call) : Safe c := by
  intro o ho a n data
  unfold visits route at ho
  repeat' split at ho
  all_goals
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ho
    repeat' (apply Or.elim ho <;> clear ho <;> intro ho)
    all_goals subst o; simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data; simp [Call.readable]

theorem bound (c : Call) : (visits c).length ≤ 24 := by
  unfold visits route
  repeat' split
  all_goals simp

theorem ready (e : Boundary c p s) (h : active c.q) :
    ∃ v, Segment c.base c.caller s (visits c) v ∧ Ready c p s v := by
  obtain ⟨he,hu,hf⟩ := (outcome c.q).mp h
  obtain ⟨v,path,r⟩ := found e he hu hf
  exact ⟨v,by simpa [visits,route,he,hu,hf] using path,r⟩

theorem skip (e : Boundary c p s) (h : ¬active c.q) :
    ∃ v, Segment c.base c.caller s (visits c) v ∧ Final c p s v 0 s := by
  by_cases he : enabled c.q
  case neg =>
    obtain ⟨_,first,l,m⟩ := disabled e he
    obtain ⟨_,exit,out⟩ := success e l m
    exact ⟨_,by simpa [visits,route,he] using first.append exit,out⟩
  by_cases hu : occupied c.q
  case neg =>
    obtain ⟨_,first,l,m⟩ := empty e he hu
    obtain ⟨_,exit,out⟩ := success e l m
    exact ⟨_,by simpa [visits,route,he,hu] using first.append exit,out⟩
  have hf : ¬configured c.q := fun x => h ((outcome c.q).mpr ⟨he,hu,x⟩)
  obtain ⟨_,first,l,m⟩ := absent e he hu hf
  obtain ⟨_,exit,out⟩ := success e l m
  exact ⟨_,by simpa [visits,route,he,hu,hf] using first.append exit,out⟩

theorem Stable.kept (h : Stable p s t) : BehaviourPenalty.RISCV64.Kept s t := by
  refine ⟨fun r keep => h.registers r ?_,h.tags,h.effects,h.cycles,h.choices⟩
  cases r <;> first | rfl | contradiction

theorem sameRead (p : Mapping) (h : t.mem = u.mem) : loadWord p t = loadWord p u := by
  funext a
  apply mapped_equal
  intro i _
  change (t.mem[(p.physical _).toNat]?).getD 0 = (u.mem[(p.physical _).toNat]?).getD 0
  rw [h]

theorem operands (e : Boundary c p s) (r : Ready c p s t) :
    loadWord p t c.add.counter = c.q.old ∧ loadWord p t c.add.count = 1 := by
  rw [sameRead p r.2.1]
  obtain ⟨_,_,one,_,_,_,_,_,_,old⟩ := e.inputs
  exact ⟨old,one⟩

end Libp2p.ScoreInvalid.RISCV64
