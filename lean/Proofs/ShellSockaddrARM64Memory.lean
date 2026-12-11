import Requirements.ShellSockaddrARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (write8_allPerm)

theorem covers_offset (p : Addr) (offset width bound : Nat) (fits : offset + width ≤ bound) :
    Covers p bound (p + BitVec.ofNat 64 offset) width := by
  intro i
  exact ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem succ_addr (p : Addr) (i : Nat) :
    p + BitVec.ofNat 64 (i + 1) = (p + 1) + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add]
  ac_rfl

private theorem allPerm_spec (m : Memory) (pred : Option Perm → Bool) (p : Addr) (n : Nat) :
    m.allPerm pred p n = true ↔ ∀ i : Fin n, pred (m.perm (p + BitVec.ofNat 64 i.val)) = true := by
  induction n generalizing p with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    rw [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨start, tail⟩ ⟨i, bound⟩
      cases i with
      | zero => simpa using start
      | succ i =>
        simp only [succ_addr p i]
        exact tail ⟨i, by omega⟩
    · intro all
      refine ⟨by simpa using all ⟨0, by omega⟩, ?_⟩
      intro i
      simpa only [Fin.val_mk, succ_addr p, BitVec.add_zero] using all ⟨i.val + 1, by omega⟩

private theorem allPresent_spec (m : Memory) (p : Addr) (n : Nat) :
    m.allNoLazyFree p n = true ↔ ∀ i : Fin n, m.isLazyFree (p + BitVec.ofNat 64 i.val) = false := by
  induction n generalizing p with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    rw [Memory.allNoLazyFree, Bool.and_eq_true, ih, Bool.not_eq_true']
    constructor
    · rintro ⟨start, tail⟩ ⟨i, bound⟩
      cases i with
      | zero => simpa using start
      | succ i =>
        simp only [succ_addr p i]
        exact tail ⟨i, by omega⟩
    · intro all
      refine ⟨by simpa using all ⟨0, by omega⟩, ?_⟩
      intro i
      simpa only [Fin.val_mk, succ_addr p, BitVec.add_zero] using all ⟨i.val + 1, by omega⟩

theorem read_subrange {m : Memory} {p q : Addr} {n k : Nat}
    (read : m.canRead p n = true) (inside : Covers p n q k) : m.canRead q k = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_spec, allPresent_spec] at read ⊢
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨j, same⟩ := inside i
    rw [same]
    exact read.1 j
  · intro i
    obtain ⟨j, same⟩ := inside i
    rw [same]
    exact read.2 j

theorem write_subrange {m : Memory} {p q : Addr} {n k : Nat}
    (write : m.canWrite p n = true) (inside : Covers p n q k) : m.canWrite q k = true := by
  simp only [Memory.canWrite, allPerm_spec] at write ⊢
  intro i
  obtain ⟨j, same⟩ := inside i
  rw [same]
  exact write j

def Frame (m n : Memory) (allowed : Addr → Prop) : Prop :=
  (∀ a, n.perm a = m.perm a) ∧ ∀ a, ¬ allowed a → n.cells a = m.cells a

theorem Frame.refl (m : Memory) (p : Addr → Prop) : Frame m m p :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans {m n t : Memory} {p : Addr → Prop}
    (first : Frame m n p) (second : Frame n t p) : Frame m t p :=
  ⟨fun a => (second.1 a).trans (first.1 a), fun a safe => (second.2 a safe).trans (first.2 a safe)⟩

theorem Frame.write8 {m : Memory} {p a : Addr} {b : BitVec 8}
    (inside : InBytes a p 1) : Frame m (m.write8 a b) (fun z => InBytes z p 1) := by
  refine ⟨?_, ?_⟩
  · intro q
    by_cases eq : q = a
    · subst q
      simp [Memory.perm, Memory.write8]
      unfold Memory.rawPerm
      cases m.cells a with
      | none => rfl
      | some c =>
        cases c with
        | mk perm bytes => cases perm <;> rfl
    · simp [Memory.perm, Memory.write8, eq]
  · intro q safe
    have ne : q ≠ a := fun eq => safe (eq ▸ inside)
    simp [Memory.write8, ne]

theorem frame_byte {m : Memory} {allowed : Addr → Prop} {p : Addr} {b : BitVec 8}
    (valid : allowed p) : Frame m (m.write8 p b) allowed := by
  have f := Frame.write8 (m := m) (b := b) (show InBytes p p 1 from ⟨0, by simp⟩)
  refine ⟨f.1, ?_⟩
  intro z outside
  apply f.2
  rintro ⟨i, same⟩
  have iz : i.val = 0 := by omega
  apply outside
  simpa [same, iz] using valid

theorem frame_write {m : Memory} {allowed : Addr → Prop} (width : MemWidth) (p v : Addr)
    (valid : ∀ i : Fin width.bytes, allowed (p + BitVec.ofNat 64 i.val)) :
    Frame m (m.writeSized width p v) allowed := by
  cases width <;>
    simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  · exact frame_byte (by simpa using valid 0)
  · exact (frame_byte (valid 0)).trans (frame_byte (valid 1))
  · exact (((frame_byte (valid 0)).trans (frame_byte (valid 1))).trans (frame_byte (valid 2))).trans (frame_byte (valid 3))
  · exact (((((((frame_byte (valid 0)).trans (frame_byte (valid 1))).trans (frame_byte (valid 2))).trans (frame_byte (valid 3))).trans (frame_byte (valid 4))).trans (frame_byte (valid 5))).trans (frame_byte (valid 6))).trans (frame_byte (valid 7))

theorem Frame.canWrite {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr) (w : Nat) :
    n.canWrite a w = m.canWrite a w := by
  unfold Memory.canWrite
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp only [Memory.allPerm, frame.1, ih]

theorem Frame.canRead {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr) (w : Nat)
    (outside : ∀ i : Fin w, ¬ p (a + BitVec.ofNat 64 i.val)) :
    n.canRead a w = m.canRead a w := by
  have lazy : n.allNoLazyFree a w = m.allNoLazyFree a w := by
    induction w generalizing a with
    | zero => rfl
    | succ w ih =>
      have head := frame.2 a (by simpa using outside 0)
      have tail : ∀ i : Fin w, ¬ p (a + 1 + BitVec.ofNat 64 i.val) := by
        intro i
        simpa only [Fin.val_mk, succ_addr] using outside ⟨i.val + 1, by omega⟩
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, head, ih (a + 1#64) tail]
  have perm : n.allPerm (·.r) a w = m.allPerm (·.r) a w := by
    clear lazy outside
    induction w generalizing a with
    | zero => rfl
    | succ w ih => simp only [Memory.allPerm, frame.1, ih]
  simp [Memory.canRead, lazy, perm]

theorem Frame.read8 {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr)
    (outside : ¬ p a) : n.read8 a = m.read8 a := by
  simp only [Memory.read8, frame.2 a outside]

theorem Frame.read32 {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr)
    (outside : ∀ i : Fin 4, ¬ p (a + BitVec.ofNat 64 i.val)) : n.read32 a = m.read32 a := by
  simp only [Memory.read32]
  rw [frame.read8 (a + 0#64) (outside 0),
      frame.read8 (a + 1#64) (outside 1),
      frame.read8 (a + 2#64) (outside 2),
      frame.read8 (a + 3#64) (outside 3)]

theorem Frame.read64 {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr)
    (outside : ∀ i : Fin 8, ¬ p (a + BitVec.ofNat 64 i.val)) : n.read64 a = m.read64 a := by
  simp only [Memory.read64]
  rw [frame.read8 (a + 0#64) (outside 0),
      frame.read8 (a + 1#64) (outside 1),
      frame.read8 (a + 2#64) (outside 2),
      frame.read8 (a + 3#64) (outside 3),
      frame.read8 (a + 4#64) (outside 4),
      frame.read8 (a + 5#64) (outside 5),
      frame.read8 (a + 6#64) (outside 6),
      frame.read8 (a + 7#64) (outside 7)]

theorem Frame.canExec {m n : Memory} {p : Addr → Prop} (frame : Frame m n p) (a : Addr) (w : Nat) :
    n.canExec a w = m.canExec a w := by
  unfold Memory.canExec
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp only [Memory.allPerm, frame.1, ih]

theorem narrow32 (m : Memory) (p : Addr) : (m.read64 p).setWidth 32 = m.read32 p := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [Memory.read64, Memory.read32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases a : i < 8
  · simp [a, bound]
  · by_cases b : i - 8 < 8
    · simp [a, b, bound]
    · by_cases c : i - 8 - 8 < 8
      · simp [a, b, c, bound]
      · simp [a, b, c, bound, show i - 8 - 8 - 8 < 8 by omega]


end Libp2p.ShellSockaddr.ARM64
