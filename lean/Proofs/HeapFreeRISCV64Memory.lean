import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.HeapFreeRISCV64Boundary
import Proofs.HeapFreeWords
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem wordOwned (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  obtain ⟨i,si,rfl⟩ := ok
  intro j hj
  change c.heap.Contains (address (address c.state i) j)
  unfold address word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.extent from by have := si.2; omega)

theorem law (e : Boundary c p s) : SeparateWords c.q c.state (loadWord p) (storeWord p) := by
  intro m i j x si sj ne
  apply mapped_outside_word
  intro y hy z hz eq
  have wi : c.writable (c.state+word i) := ⟨_,si,rfl⟩
  have wj : c.writable (c.state+word j) := ⟨_,sj,rfl⟩
  exact apartWords e.valid si sj ne c.state hz hy
    (e.injective _ _ (wordOwned e wi _ hz) (wordOwned e wj _ hy)
      ((e.contiguous _ wi z hz).trans eq.symm))

theorem sameRead (p : Mapping) (h : t.mem = u.mem) : loadWord p t = loadWord p u := by
  funext a
  apply mapped_equal
  intro i _
  change (t.mem[(p.physical _).toNat]?).getD 0 = (u.mem[(p.physical _).toNat]?).getD 0
  rw [h]

theorem sameWrites (p : Mapping) (a : Word) (h : t.mem = u.mem) (xs : List Edit) :
    (applyEdits (storeWord p) a t xs).mem = (applyEdits (storeWord p) a u xs).mem := by
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih =>
    apply ih (t := storeWord p t (a+word x.1) x.2) (u := storeWord p u (a+word x.1) x.2)
    cases t; cases u; dsimp at h; subst_vars; rfl

theorem ordinaryWord (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j) := by
  intro j hj
  exact (congrArg p.ordinary (e.contiguous a ok j hj)).mp (e.ordinary _ (wordOwned e ok j hj))

def SameOn (p : Mapping) (s t : Machine) (r : Region) : Prop :=
  ∀ a, r.Contains a → (p.view t).byteAt a = (p.view s).byteAt a

theorem patchAway (e : Boundary c p s) {a : Address} (ok : c.writable a)
    (v : Address) (r : Region) (d : ∀ x, r.Contains x → c.protected x) :
    SameOn p t (patchWord t (p.physical a) v) r := by
  intro x hx
  change ((patchWord t (p.physical a) v).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj eq
  exact e.apart _ (wordOwned e ok j hj) _ (d _ hx) (eq.trans (e.contiguous a ok j hj).symm)

end Libp2p.HeapFree.RISCV64
