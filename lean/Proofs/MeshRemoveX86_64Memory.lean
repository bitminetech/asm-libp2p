import Proofs.MeshRemoveX86_64Segments
import Proofs.ScoreMeshLeaveX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshRemove.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

variable {P Q : Val → Prop}

theorem widen (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun a out => h a (fun hp => out (sub _ hp))


theorem thenWrite {o : Mem} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  fun a ha => (g a ha).trans (h a ha)

abbrev peek := read
abbrev poke := write
theorem unchanged (m : Mem) (P : Word → Prop) : Stable P m m :=
  fun _ _ => rfl

theorem kept {P : Word → Prop} {m n : Mem} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read (fun a ha => g a (asRegion.mpr ha))

theorem changed {P : Word → Prop} {m n : Mem} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word (fun a ha => g a (asRegion.mpr ha))

theorem freshWord {m : Mem} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 32)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,BitVec.add_zero] using h)

theorem separate (e : Boundary r b s q) {a : Word} (h : localBytes s a) : ¬edits s a := by
  obtain ⟨x,y,_⟩ := e.apart a h
  rintro (f|c|m)
  · exact x (subrange 40 (by decide) f)
  · apply x
    exact subrange 0 (show 0+8 ≤ 64 by decide) (by simpa [word,BitVec.add_zero] using c)
  · exact y (subrange 288 (by decide) m)

theorem cell0 {a : Word} (h : AtByte (ptr s) 8 a) : AtByte (ptr s) 64 a :=
  subrange 0 (show 0+8 ≤ 64 by decide) (by simpa [word,BitVec.add_zero] using h)
theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 64) (hj : j+8 ≤ 64)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


theorem first (s : Cpu) : Stable (localBytes s) s.mem (write s.mem (frame s+8) (ptr s)) :=
  changed (unchanged _ _) _ _ (fun _ h => stackRange (j:=8) (by decide) h)
theorem pair (s : Cpu) : Stable (localBytes s) s.mem
    (write (write s.mem (frame s+8) (ptr s)) (frame s+16) (arg s)) :=
  changed (first s) _ _ (fun _ h => stackRange (j:=16) (by decide) h)
theorem spilled (b : Word) (s : Cpu) : Stable (localBytes s) s.mem (spills b s) :=
  changed (pair s) _ _ (fun _ h => stackBase h)

end Libp2p.MeshRemove.X86_64
