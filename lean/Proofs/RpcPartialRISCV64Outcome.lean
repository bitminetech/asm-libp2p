import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem saveOutcome (e : Boundary c p s)
    (h : At c p s t (c.base+756))
    (in6 : t.regs.get? .x16 = some (x))
    (fit190 : c.a.editWord (c.a.retained)) :
    ∃ u, Segment c.base c.caller t (saveOutcomeEvents c) u ∧ At c p s u (c.base+764) ∧
      (view p u) = ((view p t).write64 (c.a.retained) (x)) := by
  let m189 := t
  have l189 : Live c p s m189 189 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p189_2 : m189.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok189 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value189 : loadWord p m189 (c.frame+40) = c.a.retained := by
    rw [readView]
    simp only [m189,kept_view,store_view e]
    exact h.saved.output
  let m190 := advanceRegister c.base 189 m189 .x13 (c.a.retained)
  obtain ⟨h189,l190⟩ := l189.load (j:=190) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.retained) e
    (.Regidx 2) (.Regidx 13) 40 .x13 id rfl ok189 (e.readAligned _ _ ok189) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p189_2)) value189 put13 rfl (by decide) rfl
  have r189 : Recorded c (event c.base 189 (some (c.frame+40,8))) m189 m190 := by
    apply h189.recorded
    change event c.base 189 ((m189.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p189_2]; rfl
  have p190_13 : m190.regs.get? .x13 = some (c.a.retained) := by
    simp (disch := decide) only [m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p190_16 : m190.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok190 : c.writable (c.a.retained) := (.inr fit190)
  let m191 := storeAdvanced p c.base 190 m190 (c.a.retained) (x)
  obtain ⟨h190,l191⟩ := l190.store (j:=191) (ptr:=c.a.retained) (a:=c.a.retained) (word:=x) e
    (.Regidx 16) (.Regidx 13) 0 rfl ok190 (e.writeAligned _ ok190) (by change c.a.retained + 0#64 = _; simp)
    (reg13 _ _ ((prepare_read (by decide)).trans p190_13)) (reg16 _ _ ((prepare_read (by decide)).trans p190_16)) rfl
  have r190 : Recorded c (event c.base 190 (some (c.a.retained,8))) m190 m191 := by
    apply h190.recorded
    change event c.base 190 ((m190.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p190_13]; simp
  have fr190 : Same c p s m190 := Same.advance h.frame c.base 189 .x13 (c.a.retained)
  have fr191 : Same c p s m191 := store_frame e fr190 ok190
  have mem : view p m191 = ((view p t).write64 (c.a.retained) (x)) := by
    simp only [m191,m190,m189,kept_view,store_view e]
  have saved : Slots c s (view p m191) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.retained) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit190 y hx))))]
  refine ⟨m191,(r189 (r190 (.done _))),⟨⟨l191.stable,fr191,saved⟩,l191.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


end Libp2p.RpcPartial.RISCV64
