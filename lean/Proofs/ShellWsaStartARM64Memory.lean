import Proofs.ShellWsaStartARM64Segments
import Proofs.PeerEvictARM64Memory
import Models.ShellWsaStartARM64Contract
namespace Libp2p.ShellWsaStart.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {refs more : Nat} {rc : BitVec 32}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem loaded (e : Boundary b s) (h : Stable (owned s) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem frameSep (e : Boundary b s) {a : Word} (h : privateBytes s a) :
    ¬Contains (field s) 8 a := fun ha => e.independent a h (subrange 72 (by decide) ha)

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 448) (hj : j+8 ≤ 448)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : Contains (p+word i) 8 a) :
    ¬Contains (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

def savedPair (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

def saved (s : State) :=
  ((savedPair s).write64 (frame s+16) (s.readReg64 (.gpr 19))).write64 (frame s+24) (s.readReg64 (.gpr 20))

theorem pairOK (s : State) : Stable (privateBytes s) s.mem (savedPair s) := by
  have h := Stable.refl (privateBytes s) s.mem
  refine (h.word (p:=frame s) (v:=s.readReg64 .x29) ?_).word ?_
  · exact fun _ a => .inl (subrange (n:=8) 0 (by decide) (by simpa using a))
  · exact fun _ a => .inl (subrange 8 (by decide) a)

theorem saveOK (s : State) : Stable (privateBytes s) s.mem (saved s) :=
  ((pairOK s).word (p:=frame s+16) (v:=s.readReg64 (.gpr 19))
    (fun _ a => .inl (subrange 16 (by decide) a))).word
    (fun _ a => .inl (subrange 24 (by decide) a))

theorem restore (p : Word) (i j : Nat) (hi : i+8 ≤ j) (hj : j+8 ≤ 32) (x : Word) :
    (m.write64 (p+word j) x).read64 (p+word i) = m.read64 (p+word i) := by
  have h := (Stable.refl (Contains (p+word j) 8) m).word (p:=p+word j) (v:=x) (fun _ e => e)
  exact h.read64 (fun k hk => apart (i:=i) (j:=j) (p:=p) (by omega) (by omega) (.inl hi) ⟨⟨k,hk⟩,rfl⟩)

theorem stackValues (s : State) :
    (saved s).read64 (frame s) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+8) = s.readReg64 .lr ∧
    (saved s).read64 (frame s+16) = s.readReg64 (.gpr 19) ∧
    (saved s).read64 (frame s+24) = s.readReg64 (.gpr 20) := by
  unfold saved savedPair
  have zero : frame s + word 0 = frame s := BitVec.add_zero _
  refine ⟨?_,?_,?_,readWordWrite _ _ _⟩
  · have r (m : Memory) (j : Nat) (hj : 8 ≤ j) (le : j+8 ≤ 32) (v : Word) :
        (m.write64 (frame s+word j) v).read64 (frame s) = m.read64 (frame s) := by
      simpa only [zero] using restore (m:=m) (frame s) 0 j hj le v
    exact (r _ 24 (by decide) (by decide) _).trans ((r _ 16 (by decide) (by decide) _).trans
      ((r _ 8 (by decide) (by decide) _).trans (readWordWrite _ _ _)))
  · exact (restore (frame s) 8 24 (by decide) (by decide) _).trans
      ((restore (frame s) 8 16 (by decide) (by decide) _).trans (readWordWrite _ _ _))
  · exact (restore (frame s) 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _)

end Libp2p.ShellWsaStart.ARM64
