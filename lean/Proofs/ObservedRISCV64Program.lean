import Proofs.ObservedRISCV64Linear
import Reference.Observed

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset patchWord patchByte address_offset)

def location (index : Nat) (bounded : index < sites.length := by decide) : Fin sites.length := ⟨index, bounded⟩

def instructionsAt (steps : List Nat) : List Site :=
  steps.filterMap (fun i => sites[i]?)

private theorem preserve_at {a b : Machine} {except : List ArgumentReg} (frame : Preserves a b except)
    (r : ArgumentReg) (outside : r ∉ except) {value : Address} (known : r.read a = some value) :
    r.read b = some value := (frame r outside).trans known

private theorem on_boundary {p : Placement} {s u : Machine} {out : Region} {a b : Address}
    (moment : Moment p s out a u) (equal : a = b) : Moment p s out b u := equal ▸ moment

private theorem next_location (base : Address) (i j : Fin sites.length)
    (difference : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [address_offset, difference]

private def clearMem (p : Placement) (s : Machine) (out : Address) :=
  patchWord (patchWord (patchWord s (p.physical (out + 8#64)) 0)
    (p.physical (out + 16#64)) 0) (p.physical (out + 24#64)) 0

theorem setup_arguments {p : Placement} {s t : Machine} {base address selector out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 0)) t)
    (addressReg : ArgumentReg.x10.read t = some address)
    (selectorReg : ArgumentReg.x11.read t = some selector)
    (outReg : ArgumentReg.x12.read t = some out)
    (selectorSpan : ∃ region ∈ inputs, Span region selector 8)
    (selectorAligned : selector.toNat % 8 = 0) :
    ∃ final, Replay base t (instructionsAt [0, 1, 2]) final ∧
      Moment p s output (sitePC base (location 3)) final ∧
      ArgumentReg.x11.read final = some address ∧ ArgumentReg.x10.read final = some out ∧
      ArgumentReg.x17.read final = some (mappedBytes (p.view s) selector 8) ∧ final.mem = t.mem := by
  have span : ∃ region ∈ inputs, Span region (selector + sign_extend (m := 64) (0 : BitVec 12)) 8 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selectorSpan
  have aligned : (selector + sign_extend (m := 64) (0 : BitVec 12)).toNat % 8 = 0 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selectorAligned
  have ⟨runA, stateA, selectA, memA, keepA⟩ :=
    linear_load_word call (location 0) moment .x17 selector 0 selectorReg span aligned rfl execute_read_selector
  have addrA := preserve_at keepA .x10 (by simp) addressReg
  have outA := preserve_at keepA .x12 (by simp) outReg
  have ⟨runB, stateB, addrB, memB, keepB⟩ :=
    linear_move call (location 1) (on_boundary stateA (next_location base _ _ rfl)) .x10 .x11 address addrA rfl
  have outB := preserve_at keepB .x12 (by simp) outA
  have ⟨runC, stateC, outC, memC, keepC⟩ :=
    linear_move call (location 2) (on_boundary stateB (next_location base _ _ rfl)) .x12 .x10 out outB rfl
  have selC := preserve_at keepC .x17 (by simp) (preserve_at keepB .x17 (by simp) selectA)
  refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
    preserve_at keepC .x11 (by simp) addrB, outC, ?_, memC.trans (memB.trans memA)⟩
  simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selC

theorem setup_clears {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 3)) t)
    (outReg : ArgumentReg.x10.read t = some out)
    (span : ∀ off ∈ ([8, 16, 24] : List Nat), Span output (out + BitVec.ofNat 64 off) 8)
    (aligned : ∀ off ∈ ([8, 16, 24] : List Nat), (out + BitVec.ofNat 64 off).toNat % 8 = 0) :
    ∃ final, Replay base t (instructionsAt [3, 4, 5]) final ∧
      Moment p s output (sitePC base (location 6)) final ∧
      Preserves t final [] ∧ final.mem = (clearMem p t out).mem := by
  have ⟨runA, stateA, memA, keepA⟩ := linear_store_word call (location 3) moment out 0 8 outReg
    (span 8 (by simp)) (aligned 8 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 8)
  have outA := preserve_at keepA .x10 (by simp) outReg
  have ⟨runB, stateB, memB, keepB⟩ := linear_store_word call (location 4)
    (on_boundary stateA (next_location base _ _ rfl)) out 0 16 outA
    (span 16 (by simp)) (aligned 16 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 16)
  have outB := preserve_at keepB .x10 (by simp) outA
  have ⟨runC, stateC, memC, keepC⟩ := linear_store_word call (location 5)
    (on_boundary stateB (next_location base _ _ rfl)) out 0 24 outB
    (span 24 (by simp)) (aligned 24 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 24)
  refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
    keepA.trans (keepB.trans keepC), memC.trans ?_⟩
  apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
  refine memB.trans ?_
  apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
  exact memA

theorem setup_family {p : Placement} {s t : Machine} {base address out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 6)) t)
    (outReg : ArgumentReg.x10.read t = some out) (addrReg : ArgumentReg.x11.read t = some address)
    (span : ∃ region ∈ inputs, Span region address 8) (aligned : address.toNat % 8 = 0) :
    let family := mappedBytes (p.view s) address 8
    ∃ final, Replay base t (instructionsAt [6, 7, 8, 9, 10]) final ∧
      Moment p s output (sitePC base (location 11)) final ∧
      ArgumentReg.x12.read final = some (out + 8#64) ∧ ArgumentReg.x13.read final = some family ∧
      ArgumentReg.x14.read final = some 4 ∧ ArgumentReg.x15.read final = some 4 ∧
      ArgumentReg.x16.read final = some 6 ∧ final.mem = t.mem ∧
      (∀ r ∈ [.x10, .x11, .x17], ArgumentReg.read final r = ArgumentReg.read t r) := by
  have span' : ∃ region ∈ inputs, Span region (address + sign_extend (m := 64) (0 : BitVec 12)) 8 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using span
  have aligned' : (address + sign_extend (m := 64) (0 : BitVec 12)).toNat % 8 = 0 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using aligned
  have ⟨runA, stateA, cursorA, memA, keepA⟩ :=
    linear_addi call (location 6) moment .x10 .x12 out 8 outReg rfl
  have ⟨runB, stateB, familyB, memB, keepB⟩ :=
    linear_load_word call (location 7) (on_boundary stateA (next_location base _ _ rfl)) .x13 address 0
      (preserve_at keepA .x11 (by simp) addrReg) span' aligned' rfl execute_read_family
  have ⟨runC, stateC, tagC, memC, keepC⟩ :=
    linear_literal call (location 8) (on_boundary stateB (next_location base _ _ rfl)) .x14 4 rfl
  have ⟨runD, stateD, countD, memD, keepD⟩ :=
    linear_literal call (location 9) (on_boundary stateC (next_location base _ _ rfl)) .x15 4 rfl
  have ⟨runE, stateE, sixE, memE, keepE⟩ :=
    linear_literal call (location 10) (on_boundary stateD (next_location base _ _ rfl)) .x16 6 rfl
  refine ⟨_, runA.append (runB.append (runC.append (runD.append runE))),
    on_boundary stateE (next_location base _ _ rfl), ?_, ?_, ?_, ?_, sixE,
    memE.trans (memD.trans (memC.trans (memB.trans memA))), ?_⟩
  · exact preserve_at keepE .x12 (by simp) (preserve_at keepD .x12 (by simp)
      (preserve_at keepC .x12 (by simp) (preserve_at keepB .x12 (by simp) cursorA)))
  · have fact := preserve_at keepE .x13 (by simp) (preserve_at keepD .x13 (by simp)
      (preserve_at keepC .x13 (by simp) familyB))
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using fact
  · exact preserve_at keepE .x14 (by simp) (preserve_at keepD .x14 (by simp) tagC)
  · exact preserve_at keepE .x15 (by simp) countD
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact (keepE _ (by simp)).trans ((keepD _ (by simp)).trans ((keepC _ (by simp)).trans
        ((keepB _ (by simp)).trans (keepA _ (by simp)))))

#print axioms setup_family

#print axioms setup_arguments
#print axioms setup_clears

end Libp2p.Observed.RISCV64
