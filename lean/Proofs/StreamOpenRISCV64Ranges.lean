import Proofs.StreamOpenReadSlot
import Proofs.StreamOpenRISCV64ReturnCalls
import Proofs.StreamOpenRISCV64Stack
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


theorem stateFit (v : Valid c.q) : 2008 ≤ c.q.extent := StreamNew.extentMin (q:=create c.q) v.table

theorem rowAddress (p a : Word) (i : Nat) : p+a+word i = p+word (a.toNat + i) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem connBound (v : Valid c.q) : (conn c.q).toNat + 1680 ≤ c.q.extent := by
  have a := (StreamNew.ownerRange v.table).2
  have b := v.table.storage
  change (StreamNew.conn (create c.q)).toNat + 1680 ≤ (create c.q).extent
  omega

theorem slotBound (v : Valid c.q) (nz : slot c.q ≠ 0) : (slot c.q).toNat + 368 ≤ c.q.extent :=
  (StreamNew.range v.table nz).2

theorem stackWrite (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 208) :
    c.writable (c.frame+word i) := .inl ⟨i,ha,hi,rfl⟩

theorem baseWrite (e : Boundary c p s) : c.writable (c.state+1312) :=
  .inr (.inr ⟨1312,⟨by decide,by have := stateFit e.valid; omega⟩,rfl⟩)

theorem connWrite (e : Boundary c p s) (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 1680) :
    c.writable (c.state+conn c.q+word i) := by
  refine .inr (.inr ⟨(conn c.q).toNat + i,⟨?_,?_⟩,rowAddress _ _ _⟩)
  · have := connAligned e.valid; omega
  · have := connBound e.valid; omega

theorem connPart (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1680) {x : Word}
    (h : AtByte (c.state+conn c.q+word i) 8 x) : c.stateMem.Contains x := by
  rw [rowAddress] at h
  exact statePart e (by have := connBound e.valid; omega) h

theorem slotWrite (e : Boundary c p s) (nz : slot c.q ≠ 0) (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 368) :
    c.writable (c.state+slot c.q+word i) := by
  refine .inr (.inr ⟨(slot c.q).toNat + i,⟨?_,?_⟩,rowAddress _ _ _⟩)
  · have := slotAligned e.valid nz; omega
  · have := slotBound e.valid nz; omega

theorem slotPart (e : Boundary c p s) (nz : slot c.q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) {x : Word}
    (h : AtByte (c.state+slot c.q+word i) 8 x) : c.stateMem.Contains x := by
  rw [rowAddress] at h
  exact statePart e (by have := slotBound e.valid nz; omega) h

theorem packet (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t)
    (i : Nat) (lo : 48 ≤ i) (hi : i+8 ≤ 208) (ha : i % 8 = 0) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.frame+word i) v) :=
  Delta.set e d (stackWrite i ha hi) (fun _ h => .inl (tailPart lo hi h)) v

theorem slotRead (e : Boundary c p s) :
    loadWord p (allocated c p s) (c.frame+72) = slot c.q := by
  unfold allocated StreamNew.RISCV64.result
  apply readSlot (storeWord p) (loadWord p) e.valid c.state (c.frame+72) _
    (fun m => latest e m (stackWrite 72 (by decide) (by decide)))
  intro m x j al hj
  apply preserved e (.inr (.inr ⟨j,⟨al,hj⟩,rfl⟩))
    (fun _ a => .inl (framePart e (i:=72) (by decide) a))
  exact fun _ a b => e.disjoint _ (statePart e hj b) (framePart e (i:=72) (by decide) a)

end Libp2p.StreamOpen.RISCV64
