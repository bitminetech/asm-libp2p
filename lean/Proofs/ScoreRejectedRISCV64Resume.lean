import Proofs.ScoreRejectedRISCV64Called
import Proofs.ScoreInvalidRISCV64Equal
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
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



set_option maxHeartbeats 400000
private theorem allowed (r : Register) (ok : volatile r = false) (fc : r ≠ .fcsr) (ms : r ≠ .mstatus) :
    BehaviourPenalty.RISCV64.volatile r = false := by
  cases r <;> first | rfl | contradiction

variable {x : Delivery} {xs : List Delivery} {m : Machine} {a : Word}

theorem preservedState (st : Stable p s t) {d : ScoreInvalid.RISCV64.Call} {path : Trace}
    (bd : ScoreInvalid.RISCV64.Boundary d p t) (run : ScoreInvalid.RISCV64.Run d p t path u)
    (abi : ScoreInvalid.RISCV64.ABI d t u) (val : ScoreInvalid.RISCV64.Value d p t u) :
    Stable p s u ∧ controls u = raised (controls t) d.q := by
  obtain ⟨regs,ram⟩ := ScoreInvalid.RISCV64.frameAfter bd run
  have keep := abi.1
  have ctrl := st.control
  have flags : BehaviourPenalty.RISCV64.Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
      (u.regs.get? .fcsr) (u.regs.get? .mstatus) ∧ controls u = raised (controls t) d.q := by
    have f := val.2.2
    unfold raised controls
    by_cases active : ScoreInvalid.active d.q
    · rw [if_pos active] at f ⊢
      obtain ⟨ctl,status,fc,ms,fc',ms'⟩ := f.1.floating
      rw [fc,ms] at ctrl
      rw [fc',ms',fc,ms]
      exact ⟨.flags ctrl _,rfl⟩
    rw [if_neg active] at f ⊢
    rw [f.1,f.2]
    exact ⟨ctrl,rfl⟩
  refine ⟨⟨?_,keep.tags.trans st.tags,keep.effects.trans st.effects,keep.cycles.trans st.cycles,
    keep.choices.trans st.choices,st.ordinary.trans ram,flags.1,fun _ => regs⟩,flags.2⟩
  intro r ok fc ms
  refine (keep.registers r ?_).trans (st.registers r ok fc ms)
  exact allowed r ok fc ms

private theorem resultCongr (d : ScoreInvalid.RISCV64.Call) (p : Mapping) {v w : Machine} (eq : v.mem = w.mem) :
    (ScoreInvalid.RISCV64.result d p v).mem = (ScoreInvalid.RISCV64.result d p w).mem := by
  unfold ScoreInvalid.RISCV64.result ScoreInvalid.reference
  split
  · exact VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ eq
  exact eq

theorem afterMem (args : Arguments c p s t u m a x xs) {y : Machine}
    (val : ScoreInvalid.RISCV64.Value (c.inner x) p u y) :
    y.mem = (after c p a x xs m).mem := by
  have h := val.1.trans (resultCongr (c.inner x) p args.mem)
  unfold ScoreInvalid.RISCV64.result Call.inner at h
  unfold after applyOne
  rw [id_eq]
  have eq : ScoreInvalid.RISCV64.storeWord p = storeWord p := rfl
  rw [eq] at h
  exact h

open SeenFind (AtByte)
theorem resumeData (e : Boundary c p s) (args : Arguments c p s t u m a x xs)
    {y : Machine} (d : Delta p c.stateMem.Contains u y) :
    loadWord p y (c.frame+24) = a+2 ∧ loadWord p y (c.frame+32) = word xs.length := by
  have w : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  have z : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  have r : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  have one : ∀ v, AtByte (c.frame+24) 8 v → c.localMem.Contains v :=
    fun _ h => framePart e (i:=24) (by decide) h
  have two : ∀ v, AtByte (c.frame+32) 8 v → c.localMem.Contains v :=
    fun _ h => framePart e (i:=32) (by decide) h
  have inc : ∀ v, c.stateMem.Contains v → c.owned v := fun _ h => .inr (.inr h)
  have p1 : ∀ v, AtByte (c.frame+24) 8 v → c.owned v := fun v h => Or.inl (one v h)
  have p2 : ∀ v, AtByte (c.frame+32) 8 v → c.owned v := fun v h => Or.inl (two v h)
  rw [Delta.read e d inc p1 (fun v h => e.separate _ (one v h)),
      Delta.read e d inc p2 (fun v h => e.separate _ (two v h)),sameRead p args.mem,prepShape]
  constructor
  · refine (preserved e r p1 ?_ _).trans ((preserved e z p1 ?_ _).trans (latest e _ w _))
    · exact fun _ h => apart (i:=24) (j:=40) (by decide) (by decide) (by decide) h
    exact fun _ h => apart (i:=24) (j:=32) (by decide) (by decide) (by decide) h
  refine (preserved e r p2 ?_ _).trans (latest e _ z _)
  exact fun _ h => apart (i:=32) (j:=40) (by decide) (by decide) (by decide) h

end Libp2p.ScoreRejected.RISCV64
