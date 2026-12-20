import Proofs.MplexFrameGeometry
import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.MplexFrameRISCV64Boundary
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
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
  intro j hj
  rcases ok with h|h
  · exact .inl (e.slot _ h _ ⟨j,hj,rfl⟩)
  · exact .inr (Args.edit e.geometry h ⟨j,hj,rfl⟩)

theorem ordinaryWord (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j) := by
  intro j hj
  rw [e.flat]
  rcases wordOwned e ok j hj with stack|edit
  · exact e.stack _ stack
  · exact e.data _ (Args.writesData edit)

theorem loaded (e : Boundary c p s) (h : Same c p s t) :
    ImageMapped (p.view t) c.base := by
  intro i hi
  have bound : i < 752 := Nat.lt_of_lt_of_le hi (by decide +kernel)
  have cv : covers c.base 752 (c.base + word i) := ⟨i,bound,rfl⟩
  rw [← e.image i hi]
  unfold Placement.view
  simp only [e.flat,h _ (e.text _ cv) (fun x => (e.apart _ x).1 cv)]

def SameOn (p : Mapping) (s t : Machine) (r : Region) : Prop :=
  ∀ a, r.Contains a → (p.view t).byteAt a = (p.view s).byteAt a

theorem patchAway (e : Boundary c p s) {a : Address} (ok : c.writable a)
    (v : Address)  :
    SameOn p t (patchWord t (p.physical a) v) c.text := by
  intro x hx
  change ((patchWord t (p.physical a) v).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj eq
  have span : covers c.base 752 x := by
    change c.base.toNat ≤ x.toNat ∧ x.toNat < c.base.toNat+752 at hx
    refine ⟨x.toNat-c.base.toNat,by omega,?_⟩
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [word,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e.flat,e.flat] at eq
  exact (e.apart _ (wordOwned e ok j hj)).1 (by rw [eq] at span; exact span)

end Libp2p.MplexFrame.RISCV64
