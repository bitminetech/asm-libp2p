import Proofs.PeerFindX86_64Blocks

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable {p q a base : Val} {m n k : Mem} {len size : Nat}

def Changes (p : Val) (len : Nat) (m n : Mem) : Prop :=
  ∀ a, ¬ Span p len a → n.read a = m.read a

theorem Changes.refl (p : Val) (len : Nat) (m : Mem) : Changes p len m m := fun _ _ => rfl

theorem Changes.trans (h : Changes p len m n) (g : Changes p len n k) :
    Changes p len m k := fun a ha => (g a ha).trans (h a ha)

theorem Changes.agree (h : Changes p len m n) (sep : Disjoint q size p len) :
    Agree n m q size := fun a ha => h a (sep a ha)

theorem Changes.word (h : Changes p len m n) (sep : Disjoint q 8 p len) :
    n.readSize .q q = m.readSize .q q := (h.agree sep).readWord

theorem Changes.image (h : Changes p len m n) (sep : Disjoint base image.length p len)
    (code : HasImage base m) : HasImage base n := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ code
  apply List.map_congr_left
  intro i hi
  rw [h.agree sep _ ⟨i, List.mem_range.mp hi, rfl⟩]

theorem Changes.write (h : Changes p len m n) (offset : Nat) (fit : offset + 8 ≤ len)
    (addr : a = p + BitVec.ofNat 64 offset) (v : Val) :
    Changes p len m (n.writeSize .q a v) := by
  apply h.trans
  subst a
  intro b away
  exact VarintPut.X86_64.writeN_frame _ _ _ _ 8
    (fun j hj eq => away (subspan fit ⟨j,hj,eq⟩))

theorem Changes.extend (h : Changes p len m n) {off : Nat}
    (pos : p = q + BitVec.ofNat 64 off) (fit : off + len ≤ size) :
    Changes q size m n := by
  subst p
  exact fun a ha => h a (fun member => ha (subspan fit member))

theorem Changes.compare (h : Changes p len m n)
    (sep : Disjoint base ByteComparison.x86Bytes.length p len)
    (code : ByteComparison.X86_64.ImageLoaded base m) :
    ByteComparison.X86_64.ImageLoaded base n := by
  unfold ByteComparison.X86_64.ImageLoaded ByteComparison.X86_64.memoryImage at *
  refine Eq.trans ?_ code
  apply List.map_congr_left
  intro i hi
  rw [h.agree sep _ ⟨i, List.mem_range.mp hi, rfl⟩]

theorem Changes.leaf (h : Changes p len m n)
    (sep : Disjoint base ByteEquality.X86_64.image.length p len)
    (code : ByteEquality.X86_64.ImageLoaded base m) :
    ByteEquality.X86_64.ImageLoaded base n := by
  unfold ByteEquality.X86_64.ImageLoaded ByteEquality.X86_64.memoryImage at *
  refine Eq.trans ?_ code
  apply List.map_congr_left
  intro i hi
  rw [h.agree sep _ ⟨i, List.mem_range.mp hi, rfl⟩]

theorem Changes.snapshot (h : Changes p len m n) (sep : Disjoint q size p len) :
    ByteEquality.X86_64.snapshot n ⟨q, size⟩ = ByteEquality.X86_64.snapshot m ⟨q, size⟩ := by
  unfold ByteEquality.X86_64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i hn hm
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have fit : i < size := by simpa using hn
    change UInt8.ofBitVec (n.read (q + BitVec.ofNat 64 i)) = _
    rw [h.agree sep _ ⟨i, fit, rfl⟩]
    rfl

end Libp2p.PeerFind.X86_64
