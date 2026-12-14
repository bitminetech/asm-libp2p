import Proofs.FanoutClearTopicRISCV64Prefix

noncomputable section

namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def spillSlot (i : Fin 5) : Fin 39 := ⟨i.val + 1, by omega⟩
def savedRegs : List Register := [.x1,.x9,.x18,.x19,.x20]
def savedIndices : List regidx := [.Regidx 1,.Regidx 9,.Regidx 18,.Regidx 19,.Regidx 20]
def spillImm (i : Fin 5) : BitVec 12 := BitVec.ofNat 12 (8 * i.val : Nat)

structure Saved (c : Call) (s : Machine) where
  word : Fin 5 → Address
  link : word 0 = c.returnPC
  x9 : s.regs.get? .x9 = some (word 1)
  x18 : s.regs.get? .x18 = some (word 2)
  x19 : s.regs.get? .x19 = some (word 3)
  x20 : s.regs.get? .x20 = some (word 4)

private theorem spillEffective (c : Call) (i : Fin 5) :
    c.frameBase + (spillImm i).signExtend 64 = c.slot i := by
  have fixed : ∀ n : Fin 5, (spillImm n).signExtend 64 = BitVec.ofNat 64 (8 * n.val : Nat) := by decide
  exact congrArg (c.frameBase + ·) (fixed i)

private theorem wordAligned (c : Call) (i : Fin 5) (fits : 64 ≤ c.stack.toNat)
    (aligned : c.stack.toNat % 16 = 0) : (c.slot i).toNat % 8 = 0 := by
  have extent := c.stack.isLt
  have ib := i.isLt
  have f : c.frameBase.toNat = c.stack.toNat - 64 := by
    unfold Call.frameBase
    exact BitVec.toNat_sub_of_le (show 64#64 ≤ c.stack from fits)
  unfold Call.slot address
  rw [BitVec.toNat_add, f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val < (2^64 : Nat)),
    Nat.mod_eq_of_lt (by omega : c.stack.toNat - 64 + 8 * i.val < (2^64 : Nat))]
  omega

private theorem spilledDecode (j : Fin 5) :
    (siteAt (spillSlot j)).scalar = .STORE (spillImm j, savedIndices[j.val]!, .Regidx 2, 8) := by
  have selected : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases selected with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem spilledAddress (c : Call) (i : Fin 5) :
    sequential c.base (spillSlot i) = sitePC c.base ⟨i.val+2, by omega⟩ := by
  have width : ∀ k : Fin 5, (siteAt (spillSlot k)).offset + (siteAt (spillSlot k)).encoding.width =
      (siteAt ⟨k.val+2, by omega⟩).offset := by decide
  simp only [sequential, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, width]

theorem spillWord {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 5) (word : Address)
    (pc : t.regs.get? .PC = some (sitePC c.base (spillSlot i)))
    (stack : t.regs.get? .x2 = some c.frameBase)
    (known : (rX_bits savedIndices[i.val]!).run (prepare c.base (spillSlot i) t) =
       .ok word (prepare c.base (spillSlot i) t)) :
    let u := storeAdvanced p c.base (spillSlot i) t (c.slot i) word
    ClosedStep c p t u (wrapperEvent c 0 (spillSlot i)) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base ⟨i.val+2, by omega⟩) := by
  let u := storeAdvanced p c.base (spillSlot i) t (c.slot i) word
  have readStack : (rX_bits (.Regidx 2)).run (prepare c.base (spillSlot i) t) =
      .ok c.frameBase (prepare c.base (spillSlot i) t) := by
    apply ConnHandle.RISCV64.read_x2
    rw [prepareRead (by decide), stack]
  have run := e.closedStore stable loaded (spillSlot i) pc (savedIndices[i.val]!) (.Regidx 2) (spillImm i)
    word c.frameBase (c.slot i) (spilledDecode i) known readStack (spillEffective c i)
    (Or.inl ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩) (wordAligned c i e.stackFits e.stackAligned)
  have selected : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have obs : observed c.base (siteAt (spillSlot i)) t = wrapperEvent c 0 (spillSlot i) := by
    rcases selected with rfl | rfl | rfl | rfl | rfl <;>
      change (⟨_, _, (t.regs.get? .x2).map (fun sp => _)⟩ : QEvent.RISCV64.Observation) = _ <;>
      rw [stack] <;> rfl
  rw [obs] at run
  refine ⟨run.1, run.2.1, run.2.2, ?_⟩
  rw [← spilledAddress]
  exact read_put _ _ _

theorem ClosedRun.append {c : Call} {p : Mapping} {s t u : Machine} {left right}
    (a : ClosedRun c p left s t) (b : ClosedRun c p right t u) :
    ClosedRun c p (left ++ right) s u := by
  induction a with
  | done => exact b
  | next edge _ ih => exact .next edge (ih b)

private theorem savedKnown {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (save : Saved c s) (i : Fin 5)
    (unchanged : ∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x2 → t.regs.get? q = s.regs.get? q) :
    (rX_bits savedIndices[i.val]!).run (prepare c.base (spillSlot i) t) =
      .ok (save.word i) (prepare c.base (spillSlot i) t) := by
  have atReg (q : Register) (pc : q ≠ .PC) (next : q ≠ .nextPC) (sp : q ≠ .x2) :
      (prepare c.base (spillSlot i) t).regs.get? q = s.regs.get? q :=
    (prepareRead next).trans (unchanged q pc next sp)
  have selected : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases selected with rfl | rfl | rfl | rfl | rfl
  · exact read_x1 _ _ ((atReg .x1 (by decide) (by decide) (by decide)).trans
      (b.link.trans (congrArg some save.link.symm)))
  · exact readX9 _ _ ((atReg .x9 (by decide) (by decide) (by decide)).trans save.x9)
  · exact readX18 _ _ ((atReg .x18 (by decide) (by decide) (by decide)).trans save.x18)
  · exact readX19 _ _ ((atReg .x19 (by decide) (by decide) (by decide)).trans save.x19)
  · exact readX20 _ _ ((atReg .x20 (by decide) (by decide) (by decide)).trans save.x20)

def spillTrace (c : Call) (n : Nat) : List QEvent.RISCV64.Observation :=
  (List.range n).filterMap fun j =>
    if h : j < 5 then some (wrapperEvent c 0 (spillSlot ⟨j,h⟩)) else none

structure SpillStage (c : Call) (p : Mapping) (s t : Machine) (savedWord : Fin 5 → Address) (n : Nat) where
  bound : n ≤ 5
  ran : ClosedRun c p (wrapperEvent c 0 0 :: spillTrace c n) s t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base ⟨n+1, by omega⟩)
  stack : t.regs.get? .x2 = some c.frameBase
  unchanged : ∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x2 → t.regs.get? q = s.regs.get? q
  memory : t.mem = ((List.range n).foldl (fun m j =>
    if fit : j < 5 then VarintLength.RISCV64.patchWord m (p.physical (c.slot j)) (savedWord ⟨j,fit⟩)
    else m) s).mem

theorem spillPrefix {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    (save : Saved c s) (n : Nat) (fit : n ≤ 5) :
    ∃ t, SpillStage c p s t save.word n := by
  induction n with
  | zero =>
    obtain ⟨edge, stable, loaded, pc, stack⟩ := initialStack b
    refine ⟨_, ⟨by decide, .next edge (.done _), stable, loaded, pc, stack, ?_, rfl⟩⟩
    intro q pc next sp
    exact advanceRegOther _ _ _ _ _ pc next sp
  | succ n ih =>
    obtain ⟨t, stage⟩ := ih (by omega)
    let i : Fin 5 := ⟨n,by omega⟩
    let u := storeAdvanced p c.base (spillSlot i) t (c.slot i) (save.word i)
    obtain ⟨edge, stable, loaded, pc⟩ := spillWord b stage.stable stage.loaded i (save.word i)
      stage.pc stage.stack (savedKnown b save i stage.unchanged)
    have trace : spillTrace c (n+1) = spillTrace c n ++ [wrapperEvent c 0 (spillSlot i)] := by
      simp [spillTrace, List.range_succ, i, show n < 5 by omega]
    have run : ClosedRun c p (wrapperEvent c 0 0 :: spillTrace c (n+1)) s u := by
      rw [trace]
      exact stage.ran.append (.next edge (.done _))
    refine ⟨u, ⟨fit, run, stable, loaded, pc, ?_, ?_, ?_⟩⟩
    · exact (storeOther p _ _ t _ _ (by decide) (by decide)).trans stage.stack
    · intro q pc next sp
      exact (storeOther p _ _ t _ _ pc next).trans (stage.unchanged q pc next sp)
    · change (VarintLength.RISCV64.patchWord t (p.physical (c.slot i)) (save.word i)).mem = _
      rw [List.range_succ, List.foldl_append]
      change _ = (if h : n < 5 then VarintLength.RISCV64.patchWord _ _ (save.word ⟨n,h⟩) else _).mem
      simp only [show n < 5 by omega, dite_true]
      exact VarintLength.RISCV64.patchWord_mem_congr t _ _ _ stage.memory

end Libp2p.FanoutClearTopic.RISCV64
