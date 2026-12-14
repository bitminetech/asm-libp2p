import Proofs.OnSentRISCV64Epilogue

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem miss (e : Entry c p s) (here : AtSite c p s t 20) (saved : Saved c p s t)
    (zero : c.offset p s = 0) :
    ∃ v, ClosedStep c p s 20 t v ∧ Ready c p s v := by
  let v := advanceRegister c.base 20 t .x10 2#64
  have none : c.change p s = Option.none := (reference_miss zero).1
  have edge : ClosedStep c p s 20 t v := by
    refine ClosedStep.writeRegister e here.stable here.loaded 20 here.pc .x10 2#64 (by decide) rfl ?_
    intro m eq
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 2 0#64 rfl rfl
  refine ⟨v, edge, here.register _ _ rfl rfl, (unchanged _ (by decide) (by decide) (by decide)).trans saved.sp,
    saved.link, ?_, ⟨t, saved.outside, ?_⟩, ?_⟩
  · rw [none]
    exact updated _ (by decide)
  · rw [none]
    rfl
  · intro u h
    rw [none] at h
    contradiction

theorem commit (e : Entry c p s) (a : AtSite c p s t 16) (saved : Saved c p s t)
    (h : c.offset p s ≠ 0) (ptr : t.regs.get? .x7 = some (c.stateWord (c.offset p s)))
    (old : t.regs.get? .x5 = some (c.old p s)) (count : t.regs.get? .x6 = some (pick c p s)) :
    ∃ v, ClosedPath c p (path c p s [16,17,18,19]) t v ∧ Ready c p s v := by
  let x := subtract (c.old p s) (c.count p s)
  let addr := c.stateWord (c.field p s)
  let m := advanceRegister c.base 16 t .x5 x
  let d := storeAdvanced p c.base 17 m addr x
  let k := advanceRegister c.base 18 d .x10 0#64
  have s16 := subtractStep e a old count
  have a17 : AtSite c p s m 17 := a.register _ _ rfl rfl
  have saved17 : Saved c p s m := saved.register _ (by decide)
  have base : m.regs.get? .x7 = some (c.stateWord (c.offset p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans ptr
  have data : m.regs.get? .x5 = some x := updated _ (by decide)
  have write : c.writable p s addr := .inr ⟨_, update h, rfl⟩
  obtain ⟨_, _, _, align, fit⟩ := update_slot (input := c.request p s) (words := c.wordsAt p s)
    (update h) e.geometry
  have s17 : ClosedStep c p s 17 m d := by
    refine ClosedStep.store e a17.stable a17.loaded 17 a17.pc (.Regidx 5) (.Regidx 7) 144 rfl
      _ _ (location c p s) write (aligned_offset _ _ e.stateAligned align) _
      (fun z eq => read7 z _ (read_prepared eq (by decide) base))
      (fun z eq => read5 z _ (read_prepared eq (by decide) data)) ?_
    simp only [observed, expected, base, update h, Option.map_some]
    exact congrArg (fun z => Observation.mk _ _ (some (z, (8 : Nat)))) (location c p s)
  have a18 : AtSite c p s d 18 := a17.store e _ _ write rfl
  have s18 : ClosedStep c p s 18 d k := by
    refine ClosedStep.writeRegister e a18.stable a18.loaded 18 a18.pc .x10 0#64 (by decide) rfl ?_
    intro z _
    exact ShellSize.RISCV64.execute_addi z _ (.Regidx 0) (.Regidx 10) 0 0#64 rfl rfl
  have a19 : AtSite c p s k 19 := a18.register _ _ rfl rfl
  obtain ⟨v, flow⟩ := jumpFinish e a19
  have sp : d.regs.get? .x2 = some (c.stackWord 32) :=
    (stored_reg _ _ (by decide) (by decide)).trans saved17.sp
  have spK : k.regs.get? .x2 = some (c.stackWord 32) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans sp
  have statusK : k.regs.get? .x10 = some 0#64 := updated _ (by decide)
  have mem : v.mem = (patchWord m (p.physical addr) x).mem :=
    flow.mem.trans (stored_mem (p := p) (base := c.base) (i := 17) addr x)
  have view : p.view v = p.view (patchWord m (p.physical addr) x) := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]
  refine ⟨v, register_chain s16 (register_chain s17 (register_chain s18 (register_chain flow.edge (.done _)))),
    flow.active, (flow.regs .x2 (by decide) (by decide)).trans spK, ?_, ?_, ⟨m,saved17.outside,?_⟩, ?_⟩
  · rw [view]
    refine (mapped_outside_word p m _ _ _ ?_).trans saved17.link
    intro i hi j hj
    rw [← e.contiguous _ write j hj]
    exact e.frameState _ (frameWordSpan e.frameValid ⟨7, rfl⟩ i hi)
      _ (stateWordSpan (offset := c.field p s) e.stateValid fit j hj)
  · rw [update h]
    exact (flow.regs .x10 (by decide) (by decide)).trans statusK
  · rw [update h]
    exact mem
  · intro actual same
    rw [update h] at same
    cases same
    rw [view]
    exact mapped_saved_word p m _ _ (e.contiguous _ write)

end Libp2p.OnSent.RISCV64
