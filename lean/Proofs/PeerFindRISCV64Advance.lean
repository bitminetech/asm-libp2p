import Proofs.PeerFindRISCV64Arithmetic

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine}

theorem sequential_eq (base : Address) (i j : Index)
    (eq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, eq]

theorem target_eq (base : Address) (i j : Index) {n : Nat} (imm : BitVec n)
    (eq : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 =
      BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + imm.signExtend 64 = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc,eq]

theorem advance (start : At l initial 45 s) {cursor count : Address}
    (ptr : G.x19.get s = some cursor) (remaining : G.x20.get s = some count) :
    ∃ t, Segment l s t 3 [plain l.base 45, plain l.base 46, plain l.base 47] ∧ At l initial 21 t ∧
      G.x19.get t = some (cursor + 184) ∧ G.x20.get t = some (count - 1) ∧
      l.p.view t = l.p.view s ∧ ∀ r : G, r ≠ .x19 → r ≠ .x20 → r.get t = r.get s := by
  obtain ⟨a,at46⟩ := start.addi .x19 .x19 184 ptr rfl (sequential_eq _ 45 46 rfl)
  have rem := (regStep_get l.base 45 .x19 .x20 (cursor + (184#12).signExtend 64) s).trans
    ((if_neg (by decide : G.x20 ≠ G.x19)).trans remaining)
  obtain ⟨b,at47⟩ := at46.addi .x20 .x20 (-1) rem rfl (sequential_eq _ 46 47 rfl)
  obtain ⟨c,at21⟩ := at47.jump (-72) rfl (target_eq _ 47 21 (-72#21) rfl)
  refine ⟨_,(a.append b).append c,at21,?_,?_,rfl,?_⟩
  · rw [go_get,regStep_get,if_neg (by decide : G.x19 ≠ G.x20),regStep_get,if_pos rfl]
    rfl
  · rw [go_get,regStep_get,if_pos rfl,BitVec.sub_eq_add_neg]
    rfl
  · intro r a b
    rw [go_get,regStep_get,if_neg b,regStep_get,if_neg a]

theorem found (start : At l initial 43 s) {cursor node : Address}
    (ptr : G.x19.get s = some cursor) (root : G.x22.get s = some node) :
    ∃ t, Segment l s t 2 [plain l.base 43, plain l.base 44] ∧ At l initial 49 t ∧ G.x10.get t = some (cursor - node) ∧
      l.p.view t = l.p.view s ∧ ∀ r : G, r ≠ .x10 → r.get t = r.get s := by
  obtain ⟨a,at44⟩ := start.sub .x10 .x19 .x22 ptr root rfl (sequential_eq _ 43 44 rfl)
  obtain ⟨b,at49⟩ := at44.jump 12 rfl (target_eq _ 44 49 12#21 rfl)
  refine ⟨_,a.append b,at49,?_,rfl,?_⟩
  · rw [go_get,regStep_get,if_pos rfl]
  · intro r other
    rw [go_get,regStep_get,if_neg other]

theorem exhausted (start : At l initial 21 s) (empty : G.x20.get s = some 0) :
    ∃ t, Segment l s t 2 [plain l.base 21, plain l.base 48] ∧ At l initial 49 t ∧ G.x10.get t = some 0 ∧
      l.p.view t = l.p.view s ∧ ∀ r : G, r ≠ .x10 → r.get t = r.get s := by
  obtain ⟨a,at48⟩ := start.take .x20 74 empty rfl (target_eq _ 21 48 74#13 rfl)
  obtain ⟨b,at49⟩ := at48.constant .x10 0 rfl (sequential_eq _ 48 49 rfl)
  refine ⟨_,a.append b,at49,?_,rfl,?_⟩
  · rw [regStep_get,if_pos rfl]
    rfl
  · intro r other
    rw [regStep_get,if_neg other,go_get]

#print axioms advance
#print axioms found
#print axioms exhausted

end Libp2p.PeerFind.RISCV64
