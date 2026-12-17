import Proofs.OnDialRISCV64Resume
noncomputable section
namespace Libp2p.OnDial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

theorem rowFit (v : Valid q) (nz : offset q ≠ 0) {i : Nat} (lim : i+8 ≤ 1680) :
    (offset q).toNat + i + 8 ≤ q.allocation.heap.extent := by
  have := (rowBounds v nz).2
  unfold HeapAlloc.Request.extent
  omega

theorem rowAt (c : Call) (i : Nat) :
    c.row+word i = c.state+word ((offset c.q).toNat + i) := by
  simp [Call.row,row,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowW (e : Boundary c p s) (nz : offset c.q ≠ 0) (i : Nat)
    (ha : i%8 = 0) (lim : i+8 ≤ 1680) : c.writable (c.row+word i) := by
  have same := (ConnNew.outcome e.valid.allocation).2.2.2.2 nz
  have al : (offset c.q).toNat % 8 = 0 := by
    rw [offset,same]
    exact ConnNew.RISCV64.rowAligned e.valid.allocation (by rwa [offset,same] at nz)
  exact .inr (.inl ⟨(offset c.q).toNat + i,⟨by omega,rowFit e.valid nz lim⟩,rowAt c i⟩)

theorem headerW (e : Boundary c p s) (nz : offset c.q ≠ 0) : c.writable c.row := by
  simpa [word] using rowW e nz 0 (by decide) (by decide)

theorem putRow (e : Boundary c p s) (nz : offset c.q ≠ 0) (h : Delta p c.rest (spills c p s) t)
    (i : Nat) (ha : i%8 = 0) (lim : i+8 ≤ 1680) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.row+word i) v) := by
  refine Delta.set e h (rowW e nz i ha lim) ?_ v
  intro x hx
  rw [rowAt] at hx
  exact .inr (.inl (statePart e (rowFit e.valid nz lim) hx))


end Libp2p.OnDial.RISCV64
