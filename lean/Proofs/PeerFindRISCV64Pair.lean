import Proofs.PeerFindRISCV64Inputs

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}

def Working (r : G) : Bool :=
  match r with
  | .x5 | .x10 | .x11 | .x12 | .x13 => true
  | _ => false

structure Preserved (l : Layout) (sp : Address) (s t : Machine) : Prop where
  regs : ∀ r : G, Working r = false → r.get t = r.get s
  spills : ∀ k < 13, wordAt l t (slot sp k) = wordAt l s (slot sp k)

theorem Preserved.trans {t u : Machine} (a : Preserved l sp s t) (b : Preserved l sp t u) :
    Preserved l sp s u :=
  ⟨fun r h => (b.regs r h).trans (a.regs r h),fun k h => (b.spills k h).trans (a.spills k h)⟩

theorem Preserved.saved {t : Machine} (h : Preserved l sp s t) (old : Saved l initial sp s 13) :
    Saved l initial sp t 13 := by
  intro k hk
  rw [h.spills k hk,old k hk]

structure Change (l : Layout) (sp : Address) (s t : Machine) (k : Nat) (v : Address) : Prop where
  regs : ∀ r : G, r.get t = r.get s
  value : wordAt l t (slot sp k) = v
  other : ∀ j < 21, k ≠ j → wordAt l t (slot sp j) = wordAt l s (slot sp j)

theorem Change.preserve {t : Machine} {k : Nat} {v : Address}
    (h : Change l sp s t k v) (large : 13 ≤ k) : Preserved l sp s t :=
  ⟨fun r _ => h.regs r, fun j hj => h.other j (by omega) (by omega)⟩

theorem At.writeSlot {i j : Index} (h : At l initial i s) (stack : Stack l initial sp)
    (pointer : G.x2.get s = some sp) (k : Nat) (hk : k < 21)
    (src : regidx) (value : Address)
    (known : ∀ u : Machine, u.regs = s.regs →
      (rX_bits src).run (prepare l.base i u) = .ok value (prepare l.base i u))
    (shape : (siteAt i).scalar = .STORE (disp k,src,G.x2.idx,8))
    (offset : (disp k).signExtend 64 = BitVec.ofNat 64 (8*k))
    (next : sequential l.base i = sitePC l.base j) :
    ∃ t, Segment l s t 1 [writing l.base i (slot sp k)] ∧ At l initial j t ∧ Change l sp s t k value := by
  obtain ⟨one,after⟩ := h.sd src (disp k) pointer known shape (congrArg (sp + ·) offset)
    (stack.write k hk) next
  exact ⟨_,one,after,fun r => storeStep_get r _ _,(stack.write k hk).readback value i s,
    fun _ hj neq => stack.other hk hj neq i value⟩

def pairTrace (base cursor : Address) : List Event :=
  [plain base 24, reading base 25 (cursor + 16), plain base 26, plain base 27, plain base 28]

theorem loadPair {cursor query : Address} {x y : PeerID}
    (start : At l initial 24 s) (ptr : G.x19.get s = some cursor)
    (q : G.x9.get s = some query) (ql : G.x18.get s = some (idLength y))
    (leftLen : Field l initial (cursor + 16) 8 (idLength x)) :
    ∃ t, Segment l s t 5 (pairTrace l.base cursor) ∧ At l initial 29 t ∧ Preserved l sp s t ∧
      G.x10.get t = some (cursor + 24) ∧ G.x11.get t = some (idLength x) ∧
      G.x12.get t = some query ∧ G.x13.get t = some (idLength y) ∧ G.x5.get t = some 48 := by
  obtain ⟨a,h25⟩ := start.addi .x10 .x19 24 ptr rfl (sequential_eq _ 24 25 rfl)
  obtain ⟨b,h26⟩ := h25.ld .x11 .x19 16 (by rw [regStep_get]; exact ptr)
    (show cursor + (16#12).signExtend 64 = cursor + 16 from rfl) rfl leftLen.grant
    (leftLen.kept h25.frame) (sequential_eq _ 25 26 rfl)
  obtain ⟨c,h27⟩ := h26.move .x12 .x9 (x := query)
    (by simp only [regStep_get]; exact q) rfl (sequential_eq _ 26 27 rfl)
  obtain ⟨d,h28⟩ := h27.move .x13 .x18 (x := idLength y)
    (by simp only [regStep_get]; exact ql) rfl (sequential_eq _ 27 28 rfl)
  obtain ⟨e,h29⟩ := h28.constant .x5 48 rfl (sequential_eq _ 28 29 rfl)
  refine ⟨_,(((a.append b).append c).append d).append e,h29,⟨?_,fun _ _ => rfl⟩,?_,?_,?_,?_,?_⟩
  · intro r live
    simp only [regStep_get]
    cases r <;> first | rfl | contradiction
  all_goals simp only [regStep_get] <;> rfl

#print axioms loadPair

end Libp2p.PeerFind.RISCV64
