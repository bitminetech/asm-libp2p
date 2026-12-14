import Proofs.KeepOutboundRISCV64Saved
import Requirements.KeepOutboundRISCV64Access

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


open ShellPollSet.RISCV64 (patchWord_outside)
open MplexHeader.RISCV64 (mapped_equal)
variable {ps : List Peer}

def Saved (c : Call) (p : Mapping) (saved : Fin 13 → Address) (t : Machine) :=
  ∀ k, word p t (c.slot (slotOf k)) = saved k

structure Data (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address)
    (ps : List Peer) (t : Machine) : Prop where
  outside : Outside c p s t
  regs : Saved c p saved t
  contents : Contents c p t ps
  perm : ps.Perm c.input.peers

theorem Data.same (h : Data c p s saved ps t) (mem : u.mem = t.mem) :
    Data c p s saved ps u :=
  ⟨fun a no => by rw [mem];exact h.outside a no,
   fun k => (sameData mem p _ _).trans (h.regs k),
   fun i v hv => (sameData mem p _ _).trans (h.contents i v hv),h.perm⟩

theorem arrayStack : arrayRegion c ≠ stackRegion c :=
  fun eq => (by decide : 262144 ≠ 128) (congrArg Region.size eq)

theorem cellFit (e : Entry c p s saved) {n : Nat} (hn : n < c.input.peers.length) :
    Span (arrayRegion c) (c.cell n) 8 := by
  have size := e.listSize
  have cnt : c.count ≤ 65535 := e.layout.countBound
  exact bytes_span (e.valid (arrayRegion c) (by simp [regions])) (4 * n) 8
    (by change 4 * n + 8 ≤ 262144;omega)

theorem cellSpan (e : Entry c p s saved) {n : Nat} (hn : n < c.input.peers.length) :
    Span (arrayRegion c) (c.cell n) 4 := fun k hk => cellFit e hn k (by omega)

theorem savedData (e : Entry c p s saved) : Data c p s saved c.input.peers (stored c p s saved) := by
  refine ⟨?_,?_,?_,.refl _⟩
  · intro a no
    have keep (s : Machine) : (stored c p s saved).mem[a.toNat]? = s.mem[a.toNat]? := by
      unfold stored
      generalize List.finRange 13 = ks
      induction ks generalizing s with
      | nil => rfl
      | cons k ks ih =>
        rw [List.foldl_cons,ih]
        exact patchWord_outside _ _ _ _ (fun i hi eq => no (.inl ⟨slotOf k,i,hi,eq⟩))
    exact keep s
  · intro k
    rw [← spillAll]
    exact spilled e 13 (Nat.le_refl _) k k.isLt
  · intro n v h
    have bound := (List.getElem?_eq_some_iff.mp h).choose
    exact (storedOther e (by simp [regions]) arrayStack (cellSpan e bound)).trans (e.list n v h)

theorem Data.slot (h : Data c p s saved ps t) (e : Entry c p s saved) (k : Fin 16)
    (hk : 13 ≤ k.val) (value : Address) :
    Data c p s saved ps (patchWord t (p.physical (c.slot k)) value) := by
  refine ⟨?_,?_,?_,h.perm⟩
  · intro a no
    rw [patchWord_outside _ _ _ _ (fun i hi eq => no (.inl ⟨k,i,hi,eq⟩))]
    exact h.outside a no
  · intro l
    have small : (slotOf l).val < 13 := l.isLt
    exact (patchPreserves (slots e (slotOf l) k (by omega)) _ _).trans (h.regs l)
  · intro n v hv
    have bound := (List.getElem?_eq_some_iff.mp hv).choose
    rw [h.perm.length_eq] at bound
    exact (patchPreserves (outsideStack e (by simp [regions]) arrayStack (cellSpan e bound) k) _ _).trans
      (h.contents n v hv)

end Libp2p.KeepOutbound.RISCV64
