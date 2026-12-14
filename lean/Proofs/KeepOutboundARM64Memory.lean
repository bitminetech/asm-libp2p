import Requirements.KeepOutboundARM64
import Proofs.VarintLengthARM64Concurrency
import Proofs.MplexHeaderARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm)

def CodeByte (base address : Address) : Prop :=
  ListOutbound.ARM64.Span base (4 * words.length) address ∨
    ListOutbound.ARM64.Span (outboundBase base) (4 * ListOutbound.ARM64.words.length) address

private theorem imageWord_preserved {m n : Memory} {a : Address} {instruction : BitVec 32}
    (oldCanExec : m.canExec a 4 = true) (oldWord : m.read32 a = instruction)
    (perm : ∀ j : Fin 4, n.perm (a + BitVec.ofNat 64 j.val) = m.perm (a + BitVec.ofNat 64 j.val))
    (bytes : ∀ j : Fin 4, n.read8 (a + BitVec.ofNat 64 j.val) = m.read8 (a + BitVec.ofNat 64 j.val)) :
    n.canExec a 4 = true ∧ n.read32 a = instruction := by
  have p0 : n.perm a = m.perm a := by simpa using perm 0
  have p1 : n.perm (a + 1#64) = m.perm (a + 1#64) := perm 1
  have p2 : n.perm (a + 2#64) = m.perm (a + 2#64) := perm 2
  have p3 : n.perm (a + 3#64) = m.perm (a + 3#64) := perm 3
  have b0 : n.read8 a = m.read8 a := by simpa using bytes 0
  have b1 : n.read8 (a + 1#64) = m.read8 (a + 1#64) := bytes 1
  have b2 : n.read8 (a + 2#64) = m.read8 (a + 2#64) := bytes 2
  have b3 : n.read8 (a + 3#64) = m.read8 (a + 3#64) := bytes 3
  constructor
  · simpa [Memory.canExec, Memory.allPerm, p0, p1, p2, p3, BitVec.add_assoc] using oldCanExec
  · simpa [Memory.read32, b0, b1, b2, b3, BitVec.add_assoc] using oldWord

theorem keep_code {base : Address} {m n : Memory} (loaded : HasImage base m)
    (permissions : ∀ a, CodeByte base a → n.perm a = m.perm a)
    (bytes : ∀ a, CodeByte base a → n.read8 a = m.read8 a) : HasImage base n := by
  have lift {entry : Address} {image : List (BitVec 32)} (i : Fin image.length)
      (range : ∀ a, ListOutbound.ARM64.Span entry (4 * image.length) a → CodeByte base a)
      (old : (atSite entry i).toNat % 4 = 0 ∧ m.canExec (atSite entry i) 4 = true ∧
        m.read32 (atSite entry i) = image[i.val]) :
      (atSite entry i).toNat % 4 = 0 ∧ n.canExec (atSite entry i) 4 = true ∧
        n.read32 (atSite entry i) = image[i.val] := by
    have contains (j : Fin 4) : CodeByte base (atSite entry i + BitVec.ofNat 64 j.val) := by
      apply range
      refine ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega, ?_⟩
      simp [atSite, BitVec.ofNat_add, BitVec.add_assoc]
    exact ⟨old.1, imageWord_preserved old.2.1 old.2.2
      (fun j => permissions _ (contains j)) (fun j => bytes _ (contains j))⟩
  constructor
  · intro i
    exact lift i (fun _ here => .inl here) (loaded.1 i)
  · intro i
    exact lift i (fun _ here => .inr here) (loaded.2 i)

theorem write64_code {base ptr : Address} {m : Memory} (value : Address)
    (loaded : HasImage base m)
    (disjoint : ∀ j : Fin 8, ¬ CodeByte base (ptr + BitVec.ofNat 64 j.val)) :
    HasImage base (m.write64 ptr value) := by
  apply keep_code loaded
  · intro address _
    simp [Memory.write64, write8_perm]
  · intro address code
    unfold Memory.read8
    rw [write64_outside m ptr address value]
    intro j eq
    exact disjoint j (eq ▸ code)

theorem write64_writable (m : Memory) (ptr value address : Address) (n : Nat) :
    (m.write64 ptr value).canWrite address n = m.canWrite address n := by
  simp [Memory.write64, Memory.canWrite, write8_allPerm]

theorem write64_readable (m : Memory) (ptr value address : Address) (n : Nat)
    (readable : m.canRead address n = true) :
    (m.write64 ptr value).canRead address n = true :=
  MplexHeader.ARM64.Memory.write64_canRead m ptr address value n readable

end Libp2p.KeepOutbound.ARM64
