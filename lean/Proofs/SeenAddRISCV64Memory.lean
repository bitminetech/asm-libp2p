import Proofs.SeenAddReference
import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.SeenAddRISCV64Boundary
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.SeenAdd.RISCV64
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




theorem stackWord (e : Boundary c p s) {a : Address} (ok : c.localWord a) :
    ∀ j < 8, c.localMem.Contains (address a j) := by
  have atOffset (i : Nat) (hi : i+8 ≤ 48) : ∀ j < 8, c.localMem.Contains (address (c.frame+word i) j) := by
    intro j hj
    unfold address word
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (show i+j < 48 by omega)
  rcases ok with rfl|rfl|rfl|rfl
  · simpa [word] using atOffset 0 (by decide)
  · exact atOffset 8 (by decide)
  · exact atOffset 16 (by decide)
  · exact atOffset 24 (by decide)

theorem stateByte (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.extent) :
    ∀ j < 8, c.stateMem.Contains (address (c.state+word i) j) := by
  intro j hj
  unfold address word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.extent by omega)

theorem editWord (e : Boundary c p s) {a : Address} (ok : c.writable a) (no : ¬c.localWord a) :
    ∀ j < 8, c.edits (address a j) := by
  intro j hj
  have hd := e.valid.header
  rcases ok with w | rfl | rfl | rfl | ⟨i,_,h,rfl⟩
  · exact (no w).elim
  · exact .inr (region_contains_offset _ e.outputValid j hj)
  · exact .inl (stateByte e (i:=1528) (by omega) j hj)
  · exact .inl (stateByte e (i:=1536) (by omega) j hj)
  · rw [Call.row,rowOffset,show ∀ n, c.state + word n + word i = c.state + word (n + i) by intro n; simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
    have := e.valid.rowFit
    exact .inl (stateByte e (i:=c.q.head*96+c.q.entries + i) (by omega) j hj)

theorem wordOwned (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  intro j hj
  by_cases w : c.localWord a
  · exact .inl (stackWord e w j hj)
  · exact .inr (editWord e ok w j hj)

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

end Libp2p.SeenAdd.RISCV64
