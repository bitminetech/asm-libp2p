import Proofs.OnAppScoreARM64Setup

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan partition)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64 write8_allPerm)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem Retires.append {base s t u l r}
    (first : Retires base l s t) (second : Retires base r t u) : Retires base (l ++ r) s u := by
  induction first with
  | done => exact second
  | next edge rest ih => exact .next edge (ih second)

theorem peer_steps {base s t trace} (steps : Peer.ARM64.Retires (leaf base) trace s t) :
    Retires base trace s t := by
  induction steps with
  | done => exact .done _
  | next step _ ih => exact .next (.peer step) ih

omit peerPlacement in
theorem child_stack (base : Val) (s : State) :
    Peer.ARM64.frame (ready base s) = stack s := by
  change frame s + 18446744073709551536#64 = stack s
  have h := stack_child s
  bv_omega

omit peerPlacement in
theorem ready_result (base : Val) (s : State) (extent : Nat) (g : Peer.Geometry)
    (stateStack : Disjoint (node s) extent (stack s) 128)
    (inputStack : Disjoint (input s) 16 (stack s) 128)
    (valid : Peer.Valid extent g) :
    Peer.ARM64.result (ready base s) g = result s g := by
  obtain ⟨nodeEq, inputEq, _, _⟩ := ready_regs base s
  have inputAgree : Agree (before s) s.mem (input s) 8 := by
    apply before_agree
    rintro a ⟨i, hi, heq⟩ stk
    exact inputStack a ⟨i, by omega, heq⟩ (frame_member s stk)
  have stateAgree : Agree (before s) s.mem (node s) extent :=
    before_agree s (fun a h w => stateStack a h (frame_member s w))
  have handleEq : Peer.ARM64.handle (ready base s) = handle s := by
    unfold Peer.ARM64.handle handle
    rw [inputEq]
    exact inputAgree.read64
  change BitVec.ofNat 64 (Peer.lookup g (fun offset =>
    Peer.ARM64.headerAt (ready base s) (BitVec.ofNat 64 offset))
    (Peer.ARM64.handle (ready base s))) = _
  rw [handleEq]
  apply congrArg (BitVec.ofNat 64)
  unfold Peer.lookup
  dsimp only
  by_cases hit : Slot.Handle.index (handle s) < g.count
  · simp only [if_pos hit]
    have bound : g.start + Slot.Handle.index (handle s) * Peer.stride + 8 ≤ extent := by
      have h := valid.inState
      simp only [Peer.stride] at *
      omega
    have headerEq : Peer.ARM64.headerAt (ready base s)
        (BitVec.ofNat 64 (g.start + Slot.Handle.index (handle s) * Peer.stride)) =
        header s (g.start + Slot.Handle.index (handle s) * Peer.stride) := by
      unfold Peer.ARM64.headerAt header
      rw [nodeEq]
      exact (stateAgree.subspan bound).read64
    simp only [headerEq]
  · simp only [if_neg hit]

omit peerPlacement in
def peerMemory (base : Val) (s : State) (g : Peer.Geometry) : Memory :=
  Peer.ARM64.finalMemory (ready base s) g

omit peerPlacement in
theorem peer_agree (base : Val) (s : State) (g : Peer.Geometry) {p : Val} {n : Nat}
    (safe : Disjoint p n (stack s) 128) : Agree (peerMemory base s g) s.mem p n := by
  obtain ⟨_, _, outputEq, _⟩ := ready_regs base s
  intro a region
  have noPeer : ¬ Span (Peer.ARM64.frame (ready base s)) 80 a := by
    rw [child_stack]
    exact fun h => safe a region (lower_member s h)
  have noOut : ¬ Span (Peer.ARM64.output (ready base s)) 8 a := by
    rw [outputEq]
    exact fun h => safe a region (stack_member s (offset := 32) (by decide) h)
  exact (Peer.ARM64.final_outside (ready base s) g a noPeer noOut).trans
    (before_agree s (fun a h w => safe a h (frame_member s w)) a region)

omit peerPlacement in
theorem peer_perm (base : Val) (s : State) (g : Peer.Geometry) (a : Val) :
    (peerMemory base s g).perm a = s.mem.perm a :=
  (Peer.ARM64.final_perm (ready base s) g a).trans (before_perm s a)

omit peerPlacement in
theorem peer_canWrite (base : Val) (s : State) (g : Peer.Geometry) (p : Val) (n : Nat) :
    (peerMemory base s g).canWrite p n = s.mem.canWrite p n := by
  have all (m k : Memory) (same : ∀ a, m.perm a = k.perm a) (p : Val) (n : Nat) :
      m.canWrite p n = k.canWrite p n := by
    unfold Memory.canWrite
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      change (_ && _) = (_ && _)
      rw [show m.perm p = k.perm p from same p, ih]
  exact all _ _ (peer_perm base s g) p n

omit peerPlacement in
theorem peer_canRead (base : Val) (s : State) (g : Peer.Geometry) (p : Val) (n : Nat)
    (grant : s.mem.canRead p n = true) :
    (peerMemory base s g).canRead p n = true := by
  have h := before_read s p n grant
  unfold peerMemory Peer.ARM64.finalMemory Peer.ARM64.leafMemory
  apply MplexHeader.ARM64.Memory.write64_canRead
  apply MplexHeader.ARM64.Memory.write64_canRead
  apply Peer.ARM64.spent_canRead
  exact h

theorem peer_loaded {base s extent g} (e : Entry base s extent g) :
    HasImage base (peerMemory base s g) := by
  intro i
  obtain ⟨al, x, word⟩ := e.loaded i
  have agreement := (peer_agree base s g e.imageStack).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨al, agreement.canExec.trans x, agreement.read32.trans word⟩

omit peerPlacement in
theorem peer_word (base : Val) (s : State) (g : Peer.Geometry) (i : Fin 4) :
    (peerMemory base s g).read64 (frame s + BitVec.ofNat 64 (8 * i.val)) =
      (before s).read64 (frame s + BitVec.ofNat 64 (8 * i.val)) := by
  obtain ⟨_, _, outputEq, _⟩ := ready_regs base s
  have bound : 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  apply Agree.read64
  intro a word
  have localFrame := subspan (show 8 * i.val + 8 ≤ 48 by omega) word
  have pushed := subspan bound word
  have noPeer : ¬ Span (Peer.ARM64.frame (ready base s)) 80 a := by
    rw [child_stack]
    exact fun lower => partition (base := stack s) (left := 80) (right := 48) (by decide)
      a lower (stack_frame s ▸ localFrame)
  have noOut : ¬ Span (Peer.ARM64.output (ready base s)) 8 a := by
    rw [outputEq]
    exact fun result => partition (base := frame s) (left := 32) (right := 8) (by decide)
      a pushed result
  exact Peer.ARM64.final_outside (ready base s) g a noPeer noOut

omit placement peerPlacement in
def savedWord (s : State) (i : Fin 4) : Val :=
  [s.readReg64 .x29, s.readReg64 .lr, node s, input s][i.val]!

omit placement peerPlacement in
theorem before_word (s : State) (i : Fin 4) :
    (before s).read64 (frame s + BitVec.ofNat 64 (8 * i.val)) = savedWord s i := by
  have neq (i j : Nat) (distinct : i ≠ j) (bi : i < 4) (bj : j < 4) :
      Disjoint (frame s + BitVec.ofNat 64 (8*i)) 8 (frame s + BitVec.ofNat 64 (8*j)) 8 := by
    rintro a ⟨x,hx,ax⟩ ⟨y,hy,ay⟩
    have rel := (BitVec.add_right_inj (frame s)).mp
      (show frame s + BitVec.ofNat 64 (8*i+x) = frame s + BitVec.ofNat 64 (8*j+y) by
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay)
    have relNat := congrArg BitVec.toNat rel
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8*i+x < 2^64 by omega),
      Nat.mod_eq_of_lt (show 8*j+y < 2^64 by omega)] at relNat
    omega
  have far {m : Memory} (i j : Nat) (dist : i ≠ j) (bi : i < 4) (bj : j < 4) (v : Val) :
      (m.write64 (frame s + BitVec.ofNat 64 (8*j)) v).read64 (frame s + BitVec.ofNat 64 (8*i)) =
        m.read64 (frame s + BitVec.ofNat 64 (8*i)) :=
    (Agree.write64 (fun _ _ => rfl) (neq i j dist bi bj)).read64
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with h | h | h | h <;> simp only [h, savedWord, before, show (8*0 : Nat) = 0 from rfl,
    BitVec.add_zero, List.getElem!_cons_succ, List.getElem!_cons_zero]
  · have f3 (m : Memory) : (m.write64 (frame s + 24) (input s)).read64 (frame s) =
        m.read64 (frame s) := by
      simpa using (far (m := m) 0 3 (by decide) (by decide) (by decide) (input s))
    have f2 (m : Memory) : (m.write64 (frame s + 16) (node s)).read64 (frame s) =
        m.read64 (frame s) := by
      simpa using (far (m := m) 0 2 (by decide) (by decide) (by decide) (node s))
    have f1 (m : Memory) : (m.write64 (frame s + 8) (s.readReg64 .lr)).read64 (frame s) =
        m.read64 (frame s) := by
      simpa using (far (m := m) 0 1 (by decide) (by decide) (by decide) (s.readReg64 .lr))
    rw [f3, f2, f1]
    exact read64_after_write64 _ _ _
  · have f3 (m : Memory) : (m.write64 (frame s + 24) (input s)).read64 (frame s + 8) =
        m.read64 (frame s + 8) :=
      far 1 3 (by decide) (by decide) (by decide) (input s)
    have f2 (m : Memory) : (m.write64 (frame s + 16) (node s)).read64 (frame s + 8) =
        m.read64 (frame s + 8) :=
      far 1 2 (by decide) (by decide) (by decide) (node s)
    change _ = s.readReg64 .lr
    erw [f3, f2]
    exact read64_after_write64 _ _ _
  · have f3 (m : Memory) : (m.write64 (frame s + 24) (input s)).read64 (frame s + 16) =
        m.read64 (frame s + 16) :=
      far 2 3 (by decide) (by decide) (by decide) (input s)
    erw [f3]
    exact read64_after_write64 _ _ _
  · exact read64_after_write64 _ _ _

end Libp2p.OnAppScore.ARM64
