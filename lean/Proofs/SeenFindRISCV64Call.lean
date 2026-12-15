import Proofs.SeenFindRISCV64Setup
import Proofs.SeenFindRISCV64Safety

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg11 reg12 put5 put6 put7 put11 put12)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def result (c : Call) (p : Mapping) (s : Machine) :=
  patchWord (spills c p s) (p.physical c.output) (IdxFind.reference c.q)

theorem spill_other (e : Boundary c p s) (i j : Nat) (v : Address) (m : Machine)
    (hi : c.frameWord (c.slot i)) (hj : c.frameWord (c.slot j))
    (bound : j ≤ 16) (apart : i + 8 ≤ j) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot j)) v)) (c.slot i) 8 =
    mappedBytes (p.view m) (c.slot i) 8 := by
  apply mapped_outside_word
  intro x hx y hy same
  rw [← e.contiguous _ (.inl hj) y hy] at same
  apply e.frameInjective _ _ (e.frameSpan hi x hx) (e.frameSpan hj y hy) _ same
  intro eq
  rw [Call.slot,Call.slot,address_offset,address_offset,BitVec.add_right_inj] at eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem stackSaved (e : Boundary c p s) :
    let m := p.view (spills c p s)
    mappedBytes m (c.slot 0) 8 = c.caller ∧ mappedBytes m (c.slot 8) 8 = c.input ∧
    mappedBytes m (c.slot 16) 8 = c.output := by
  simp only [spills]
  refine ⟨?_,?_,mapped_saved_word _ _ _ _ (e.contiguous _ (.inl (slot16 c)))⟩
  · rw [spill_other e 0 16 _ _ (slot0 c) (slot16 c) (by decide) (by decide),
      spill_other e 0 8 _ _ (slot0 c) (slot8 c) (by decide) (by decide)]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl (slot0 c)))
  · rw [spill_other e 8 16 _ _ (slot8 c) (slot16 c) (by decide) (by decide)]
    exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl (slot8 c)))

theorem keepStack (e : Boundary c p s) {a : Address} (h : c.frameWord a) (v : Address) (m : Machine) :
    mappedBytes (p.view (patchWord m (p.physical c.output) v)) a 8 = mappedBytes (p.view m) a 8 := by
  apply mapped_outside_word
  intro i hi j hj
  rw [← e.contiguous _ (.inr rfl) j hj]
  exact e.frameOutput _ (e.frameSpan h i hi) _ (region_contains_offset _ e.outValid j hj)

theorem slotReads (e : Boundary c p s) :
    mappedBytes (p.view (result c p s)) (c.slot 8) 8 = c.input ∧
    mappedBytes (p.view (result c p s)) (c.slot 16) 8 = c.output ∧
    mappedBytes (p.view (expected c p s)) (c.slot 0) 8 = c.caller := by
  obtain ⟨ra,query,out⟩ := stackSaved e
  unfold result expected
  rw [keepStack e (slot8 c),keepStack e (slot16 c),keepStack e (slot0 c),keepStack e (slot0 c)]
  exact ⟨query,out,ra⟩

theorem headerRead (e : Boundary c p s) (i : Nat) (hi : i ≤ 40) :
    mappedBytes (p.view (result c p s)) (c.input+BitVec.ofNat 64 i) 8 =
      mappedBytes (p.view s) (c.input+BitVec.ofNat 64 i) 8 := by
  have keep := (spillsAway e e.frameInput).trans (outAway e (IdxFind.reference c.q) e.outputInput)
  apply mapped_equal
  intro j hj
  apply keep
  rw [address_offset]
  exact region_contains_offset _ e.argValid _ (show i+j < 80 by omega)

structure Resume (c : Call) (p : Mapping) (s t : Machine) : Prop where
  start : ∃ u, Staged c p s u ∧ IdxFind.RISCV64.FirstReturn (leaf c.base) (c.base+12) u (inner c) t
  live : Live c p s t 5
  resultAt : t.regs.get? .x10 = some 0#64
  sp : t.regs.get? .x2 = some c.frameBase
  mem : t.mem = (result c p s).mem
  bound : (inner c).length ≤ (10*c.q.count+22)*c.q.entries.length+20

theorem invoke (e : Boundary c p s) : ∃ t, Resume c p s t := by
  obtain ⟨u,h⟩ := setup e
  have cb := nested e h
  obtain ⟨t,run,stable,status,mem⟩ := IdxFind.RISCV64.call cb
  have term : IdxFind.RISCV64.TerminationClaim := IdxFind.RISCV64.equal.termination
  obtain ⟨_,_,bound,_,_⟩ := term _ _ _ _ _ _ _ _ cb
  have target : t.regs.get? .PC = some (c.base+12) := by
    have ends {b r : Address} {x y : Machine} {xs : List Observation}
        (z : IdxFind.RISCV64.FirstReturn b r x xs y) : y.regs.get? .PC = some r := by
      induction z with
      | done _ ret => exact ret
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have same : t.mem = (result c p s).mem :=
    mem.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h.mem)
  have loaded := keepImage e ((spillsAway e e.frameText).trans
    (outAway e (IdxFind.reference c.q) e.outputText))
  refine ⟨t,⟨u,h,run.serial⟩,⟨h.stable.nested stable,?_,target⟩,status,
    (stable.registers .x2 rfl).trans h.sp,same,bound⟩
  simpa only [Placement.view,same,result] using loaded

end Libp2p.SeenFind.RISCV64
