import Proofs.PeerDownClose
import Proofs.PeerDownRISCV64Emit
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




theorem unlink (e : Boundary c p s) (l41 : Live c p s t 41)
    (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t) :
    ∃ u, Segment c.base c.caller t (unlinkEvents c) u ∧ Live c p s u 48 ∧
      u.mem = (storeWord p (storeWord p (storeWord p t (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)).mem ∧ controls u = controls t ∧
      u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.request) ∧
      u.regs.get? .x12 = some (c.a.peer) := by
  let m41 := t
  have p41_2 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok41 : c.readable (c.frame+48) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have value41 : loadWord p m41 (c.frame+48) = c.a.state := by
    exact slots.state
  let m42 := advanceRegister c.base 41 m41 .x10 (c.a.state)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.frame) (a:=c.frame+48) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 48 .x10 id rfl ok41 (e.aligned _ ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p41_2)) value41 put10 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+48,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p41_2]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok42 : c.readable (c.frame+56) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have value42 : loadWord p m42 (c.frame+56) = c.a.request := by
    exact slots.request
  let m43 := advanceRegister c.base 42 m42 .x11 (c.a.request)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok42 (e.aligned _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put11 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+56,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p42_2]; rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok43 : c.readable (c.frame+72) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have value43 : loadWord p m43 (c.frame+72) = c.a.peer := by
    exact slots.peer
  let m44 := advanceRegister c.base 43 m43 .x12 (c.a.peer)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.peer) e
    (.Regidx 2) (.Regidx 12) 72 .x12 id rfl ok43 (e.aligned _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) value43 put12 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+72,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p43_2]; rfl
  have ex44 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 44 m44) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m45 := advanceRegister c.base 44 m44 .x5 (BitVec.allOnes 64)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x5 (BitVec.allOnes 64) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have p45_12 : m45.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p45_5 : m45.regs.get? .x5 = some (BitVec.allOnes 64) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok45 : c.writable (c.a.peer+8) := (.inr (.inl (.inr (.inl rfl))))
  let m46 := storeAdvanced p c.base 45 m45 (c.a.peer+8) (BitVec.allOnes 64)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (ptr:=c.a.peer) (a:=c.a.peer+8) (word:=BitVec.allOnes 64) e
    (.Regidx 5) (.Regidx 12) 8 rfl ok45 (alignWrite e ok45) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p45_12)) (reg5 _ _ ((prepare_read (by decide)).trans p45_5)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.a.peer+8,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x12).map fun a => (a+8#64,8)) = _
    rw [p45_12]; rfl
  have p46_12 : m46.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p46_5 : m46.regs.get? .x5 = some (BitVec.allOnes 64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok46 : c.writable (c.a.peer+80) := (.inr (.inl (.inr (.inr (.inl rfl)))))
  let m47 := storeAdvanced p c.base 46 m46 (c.a.peer+80) (BitVec.allOnes 64)
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (ptr:=c.a.peer) (a:=c.a.peer+80) (word:=BitVec.allOnes 64) e
    (.Regidx 5) (.Regidx 12) 80 rfl ok46 (alignWrite e ok46) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p46_12)) (reg5 _ _ ((prepare_read (by decide)).trans p46_5)) rfl
  have r46 : Recorded c (event c.base 46 (some (c.a.peer+80,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x12).map fun a => (a+80#64,8)) = _
    rw [p46_12]; rfl
  have p47_12 : m47.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p47_5 : m47.regs.get? .x5 = some (BitVec.allOnes 64) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok47 : c.writable (c.a.peer+88) := (.inr (.inl (.inr (.inr (.inr (.inl rfl))))))
  let m48 := storeAdvanced p c.base 47 m47 (c.a.peer+88) (BitVec.allOnes 64)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (ptr:=c.a.peer) (a:=c.a.peer+88) (word:=BitVec.allOnes 64) e
    (.Regidx 5) (.Regidx 12) 88 rfl ok47 (alignWrite e ok47) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p47_12)) (reg5 _ _ ((prepare_read (by decide)).trans p47_5)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.a.peer+88,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x12).map fun a => (a+88#64,8)) = _
    rw [p47_12]; rfl
  refine ⟨m48,(r41 (r42 (r43 (r44 (r45 (r46 (r47 (.done _)))))))),l48,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m48,m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,sp]


end Libp2p.PeerDown.RISCV64
