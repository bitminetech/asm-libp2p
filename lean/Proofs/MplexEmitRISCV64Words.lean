import Proofs.MplexEmitRISCV64Carry
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem tailWord (c : Call) (i : Nat) (lo : 112 ≤ i) (hi : i+8 ≤ 224) :
    ∀ x, AtByte (c.frame+word i) 8 x → c.rest x := by
  rintro _ ⟨⟨j,hj⟩,rfl⟩
  exact .inl ⟨i+j,by omega,by omega,by simp only [word,address,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem localWord (e : Boundary c p s) (i : Nat) (al : i%8=0) (hi : i+8 ≤ 224) :
    Private p c.scratch (c.frame+word i) :=
  privateOf (fun j hj => .inl (stackWord e ⟨i,al,hi,rfl⟩ j hj))
    (e.contiguous _ (.inl ⟨i,al,hi,rfl⟩))

theorem receiptWord (e : Boundary c p s) : ∀ x, AtByte c.receipt 8 x → c.rest x := by
  rintro _ ⟨⟨j,hj⟩,rfl⟩
  exact .inr (.inr (.inl (region_contains_offset _ e.receiptValid j hj)))

theorem stackAfter (e : Boundary c p s) (m : Machine) (v : Word)
    {a : Word} (ok : c.writable a) (i j : Nat) (hi : i+8 ≤ j) (hj : j+8 ≤ 224)
    (eq : a = c.frame+word j) :
    loadWord p (storeWord p m a v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  subst a
  apply preserved e ok (fun _ x => .inl (framePart e (by omega) x))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega


end Libp2p.MplexEmit.RISCV64
