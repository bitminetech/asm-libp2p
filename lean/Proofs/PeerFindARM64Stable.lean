import Proofs.PeerFindARM64Steps
import Requirements.PeerFindARM64Boundary

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

open ByteComparison.ARM64 (platform)

def Stable (s t : State) : Prop :=
  platform t = platform s ∧ t.regs.read 18#5 = s.regs.read 18#5

private theorem kept_write (v : State) (r : Reg) (x : Address) (h : r ≠ .gpr 18#5) :
    Stable v (v.writeReg64 r x) := by
  cases r with
  | sp | xzr => exact ⟨rfl,rfl⟩
  | gpr i =>
    have ne : 18#5 ≠ i := fun eq => h (congrArg Reg.gpr eq.symm)
    by_cases z : i = 31#5 <;>
      simp [Stable,platform,VarintLength.ARM64.ambient,State.writeReg64,z,RegFile.read,
        RegFile.write,ne]

private theorem stable_pc (v w : State) (a : Address) :
    Stable v (w.setPC a) ↔ Stable v w := Iff.rfl
private theorem stable_mem (v w : State) (m : Memory) :
    Stable v (w.setMem m) ↔ Stable v w := Iff.rfl
private theorem stable_advance (v w : State) :
    Stable v w.advancePC ↔ Stable v w := Iff.rfl
private theorem stable_write (v w : State) (r : Reg) (x : Address) (h : r ≠ .gpr 18#5) :
    Stable v (w.writeReg64 r x) ↔ Stable v w := by
  have z := kept_write w r x h
  unfold Stable; rw [z.1,z.2]

theorem effect_stable (s : State) (i : Fin words.length) :
    Stable s (effect s instructions[i.val]!) := by
  obtain ⟨i,bound⟩ := i
  change i < 49 at bound
  have casesAt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructions,List.getElem!_eq_getElem?_getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,effect,evalAddrMode,
    updated,write]
  all_goals try split
  all_goals simp (disch := decide) only [stable_pc,stable_mem,stable_advance,stable_write]
  all_goals exact ⟨rfl,rfl⟩

theorem Run.stable {events : List Event} (h : Run base events s t) : Stable s t := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | @wrapper v w es i pc live fetched grant tail ih =>
    rw [instruction_effect base i v grant] at ih
    exact ⟨ih.1.trans (effect_stable v i).1,ih.2.trans (effect_stable v i).2⟩
  | comparator _ _ inner _ ih =>
    exact ⟨ih.1.trans inner.stable.1,ih.2.trans (inner.stable.2 18 (by decide))⟩

def silent : Instr → Bool
  | .system .. => false
  | _ => true

theorem silent_eval (p q : Program) (i : Instr) (h : silent i = true) (v : State) :
    p.evalInst i v = q.evalInst i v := by
  cases i <;> first | rfl | contradiction

theorem cmp_silent : ∀ i : ByteComparison.ARM64.Site,
    silent (ByteComparison.ARM64.instructions[i.val]'i.isLt) = true := by decide +kernel

theorem eq_silent : ∀ i : ByteEquality.ARM64.Site,
    silent (ByteEquality.ARM64.instructions[i.val]'i.isLt) = true := by decide +kernel

theorem Run.until {events : List Event} (h : Run base events u t)
    (b : Boundary base s extent table id es) :
    StepsUntil (program base) (fun v => v.pc = s.readReg64 .lr) u t := by
  induction h with
  | done => exact .refl _
  | wrapper i pc live fetched _ _ ih =>
    exact .step (by simpa only [pc] using Ne.symm (b.returnSelf i)) (.exec live fetched) ih
  | comparator _entry _link inner _tail ih =>
    have path := inner.path
    clear inner _tail _entry _link
    induction path with
    | done => exact ih
    | next one _ later =>
      cases one with
      | @wrapper i _ _ one =>
        obtain ⟨pc,live,fetch,rfl⟩ := one
        have more := later ih
        rw [silent_eval _ (program base) _ (cmp_silent i)] at more
        exact .step (by simpa only [pc] using Ne.symm (b.returnCmp i)) (.exec live fetch) more
      | @callee i _ _ one =>
        cases one with
        | exec pc live fetch =>
          have more := later ih
          rw [silent_eval _ (program base) _ (eq_silent i)] at more
          exact .step (by simpa only [pc] using Ne.symm (b.returnEq i)) (.exec live fetch) more

#print axioms Run.stable
#print axioms Run.until
end Libp2p.PeerFind.ARM64
