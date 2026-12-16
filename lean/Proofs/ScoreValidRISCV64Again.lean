import Proofs.ScoreValidRISCV64Start
import Proofs.ScoreValidRISCV64Read
import Proofs.ScoreValidRISCV64Transfer
import Proofs.ScoreValidRISCV64Control
noncomputable section
namespace Libp2p.ScoreValid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem again {a : Word} {xs : List Delivery} {m : Machine} (e : Boundary c p s) (h : Ready c p s t 19 m)
    (ptr : loadWord p t (c.frame+24) = a+2) (count : loadWord p t (c.frame+32) = word xs.length) :
    ∃ u, Segment c.base c.caller t (resumeTrace c) u ∧ Ready c p s u 9 (storeWord p m (c.frame+56) 0) ∧
      u.regs.get? .x12 = some (a+2) ∧ u.regs.get? .x14 = some (word xs.length) ∧
      controls u = controls t := by
  obtain ⟨l19,sp,mem⟩ := h
  let m19 := t
  have ptr19 : m19.regs.get? .x2 = some (c.frame) := by
    exact sp
  have ok19 : c.readable (c.frame+24) 8 := .inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩
  have read19 : loadWord p m19 (c.frame+24) = a+2 := by
    exact ptr
  let m20 := advanceRegister c.base 19 m19 .x12 (a+2)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+24) (word:=a+2) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok19 (alignRead e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19)) read19 put12 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr19]; rfl
  have ptr20 : m20.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m20,m19,go_other,advance_other,advance_known,sp,redirected,store_other,controls]
  have ok20 : c.readable (c.frame+32) 8 := .inl ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩
  have read20 : loadWord p m20 (c.frame+32) = word xs.length := by
    exact count
  let m21 := advanceRegister c.base 20 m20 .x14 (word xs.length)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.frame) (a:=c.frame+32) (word:=word xs.length) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok20 (alignRead e ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20)) read20 put14 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+32,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr20]; rfl

  have sp21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,m20,m19,advance_other,sp]
  have ok21 : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+56) 0
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (word:=0) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 0) (.Regidx 2) 56 rfl ok21 (alignWrite e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp21)) rfl rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+56,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [sp21]; rfl
  let m23 := redirect c.base 22 9 m22
  obtain ⟨h22,l23⟩ := l22.taken (j:=9) e (branch22 e l22)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r19 (r20 (r21 (r22 (.done _)))),⟨l23,?_,storeEq mem _ _ p⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m23,m22,m21,m20,m19,go_other,advance_other,advance_known,sp,redirected,store_other,controls]

end Libp2p.ScoreValid.RISCV64
