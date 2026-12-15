import Proofs.SeenFindRISCV64Boundary
import Proofs.SeenFindTransport
import Proofs.IdxFindRISCV64Equal

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (physicalApart)
open ShellPollSet.RISCV64 (patchWord_outside)

theorem Boundary.frameSpan {c : Call} {p : Mapping} {s : Machine} (e : Boundary c p s)
    {a : Address} (word : c.frameWord a) : Span c.wholeFrame a 8 := by
  rcases word with ⟨i, rfl⟩
  intro j hj
  unfold Call.slot
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (by change i.val * 8 + j < 32; have := i.isLt; omega)


variable {c : Call} {p : Mapping} {s t u : Machine}

def SameOn (p : Mapping) (s t : Machine) (r : Region) : Prop :=
  ∀ a, r.Contains a → (p.view t).byteAt a = (p.view s).byteAt a

theorem patchAway (e : Boundary c p s) {a : Address} (ok : c.frameWord a ∨ a = c.output)
    (v : Address) (r : Region) (d : ∀ i < 8, ∀ x, r.Contains x →
      p.physical (a + BitVec.ofNat 64 i) ≠ p.physical x) :
    SameOn p t (patchWord t (p.physical a) v) r := by
  intro x hx
  change ((patchWord t (p.physical a) v).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
  rw [patchWord_outside]
  intro j hj eq
  apply d j hj x hx
  rw [e.contiguous a ok j hj]
  exact eq.symm

theorem slot0 (c : Call) : c.frameWord (c.slot 0) := ⟨0,rfl⟩
theorem slot8 (c : Call) : c.frameWord (c.slot 8) := ⟨1,rfl⟩
theorem slot16 (c : Call) : c.frameWord (c.slot 16) := ⟨2,rfl⟩

theorem frameAway (e : Boundary c p s) {a : Address} (ok : c.frameWord a) (v : Address)
    {r : Region} (apart : physicalApart p c.wholeFrame r) :
    SameOn p t (patchWord t (p.physical a) v) r :=
  patchAway e (.inl ok) v r (fun i hi => apart _ (e.frameSpan ok i hi))

theorem SameOn.trans {r : Region} (a : SameOn p s t r) (b : SameOn p t u r) : SameOn p s u r :=
  fun x hx => (b x hx).trans (a x hx)

theorem spillsAway (e : Boundary c p s) {r : Region} (apart : physicalApart p c.wholeFrame r) :
    SameOn p s (spills c p s) r :=
  ((frameAway e (slot0 c) c.caller apart).trans (frameAway e (slot8 c) c.input apart)).trans
    (frameAway e (slot16 c) c.output apart)

theorem outAway (e : Boundary c p s) (v : Address) {r : Region} (apart : physicalApart p c.out r) :
    SameOn p t (patchWord t (p.physical c.output) v) r :=
  patchAway e (.inr rfl) v r (fun i hi => apart _ (region_contains_offset _ e.outValid i hi))

theorem keepImage (e : Boundary c p s) (h : SameOn p s t c.text) :
    ImageMapped (p.view t) c.base := by
  intro i hi
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (h _ (region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi len))).trans (e.image i hi)

theorem keepIdx (e : Boundary c p s) (h : SameOn p s t c.idxText) :
    IdxFind.RISCV64.ImageMapped (p.view t) (leaf c.base) := by
  intro i hi
  have len : IdxFind.RISCV64.image.length ≤ IdxFind.RISCV64.executableExtent := by decide +kernel
  exact (h _ (region_contains_offset _ e.idxValid i (Nat.lt_of_lt_of_le hi len))).trans (e.idxImage i hi)

end Libp2p.SeenFind.RISCV64
