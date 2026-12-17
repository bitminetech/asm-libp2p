import Proofs.ShellClockARM64WindowsSegments
import Models.ShellClockARM64WindowsBoundary
import Proofs.PeerEvictARM64Memory
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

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

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 32) (hj : j+8 ≤ 32)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : Contains (p+word i) 8 a) :
    ¬Contains (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

theorem pairOK (s : State) : Stable (body s) s.mem (saved s) := by
  have h := Stable.refl (body s) s.mem
  refine (h.word (p:=frame s) (v:=s.readReg64 .x29) ?_).word ?_
  · exact fun _ a => (subrange (n:=8) 0 (by decide) (by simpa using a))
  · exact fun _ a => (subrange 8 (by decide) a)

theorem restore (p : Word) (i j : Nat) (hi : i+8 ≤ j) (hj : j+8 ≤ 32) (x : Word) :
    (m.write64 (p+word j) x).read64 (p+word i) = m.read64 (p+word i) := by
  have h := (Stable.refl (Contains (p+word j) 8) m).word (p:=p+word j) (v:=x) (fun _ e => e)
  exact h.read64 (fun k hk => apart (i:=i) (j:=j) (p:=p) (by omega) (by omega) (.inl hi) ⟨⟨k,hk⟩,rfl⟩)

theorem stackValues (s : State) :
    (saved s).read64 (frame s) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+8) = s.readReg64 .lr := by
  unfold saved
  have zero : frame s + word 0 = frame s := BitVec.add_zero _
  have r (m : Memory) (j : Nat) (hj : 8 ≤ j) (le : j+8 ≤ 32) (v : Word) :
      (m.write64 (frame s+word j) v).read64 (frame s) = m.read64 (frame s) := by
    simpa only [zero] using restore (m:=m) (frame s) 0 j hj le v
  exact ⟨(r _ 8 (by decide) (by decide) _).trans (readWordWrite _ _ _),readWordWrite _ _ _⟩

def Retained (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 28 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0


theorem geometry (e : Boundary b s) :
    (frame s).toNat % 16 = 0 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  rw [frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
  change (s.sp.toNat - 32) % 16 = 0
  omega


theorem combine (x : Retained s u) (y : Kept u v) : Retained s v := by
  exact ⟨fun j lo hi => (y.1 j lo (by omega)).trans (x.1 j lo hi),
    fun j lo hi => (y.2.1 j lo hi).trans (x.2.1 j lo hi),y.2.2.trans x.2.2⟩


theorem slice {p x : Word} {k n c : Nat} (size : k+n ≤ c)
    (h : Contains (p+word k) n x) : Contains p c x :=
  subrange k size h

theorem disjoint {x p : Word} {j n k l : Nat} (hj : j+n ≤ 56) (hk : k+l ≤ 56)
    (apart : j+n ≤ k ∨ k+l ≤ j) (hx : Contains (p+word j) n x) :
    ¬Contains (p+word k) l x := by
  obtain ⟨⟨r,hr⟩,rfl⟩ := hx
  intro h
  obtain ⟨⟨t,ht⟩,eq⟩ := h
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem fixed {P : Word → Prop} (h : Stable P m n) {p : Word}
    (sub : ∀ x, Contains p 8 x → ¬P x) : n.read64 p = m.read64 p :=
  h.read64 (fun j hj => sub _ ⟨⟨j,hj⟩,rfl⟩)

theorem afterWrite {x p v : Word} (away : ∀ a, Contains x 8 a → ¬Contains p 8 a) :
    (m.write64 p v).read64 x = m.read64 x := by
  have h : Stable (Contains p 8) m m := Stable.refl _ _
  exact fixed (h.word fun _ d => d) away

theorem other {p v : Word} (j k : Nat) (hj : j+8 ≤ 56) (hk : k+8 ≤ 56)
    (apart : j+8 ≤ k ∨ k+8 ≤ j) :
    (m.write64 (p+word k) v).read64 (p+word j) = m.read64 (p+word j) :=
  afterWrite (fun _ h => disjoint hj hk apart h)

def initial (s : State) := (saved s).write64 (frame s+16) (entry s)
theorem initialOK (s : State) : Stable (body s) s.mem (initial s) :=
  (pairOK s).word fun _ hp => subrange 16 (by decide) hp

theorem savedOK (s : State) :
    (initial s).read64 (frame s) = s.readReg64 .x29 ∧
    (initial s).read64 (frame s+8) = s.readReg64 .lr ∧
    (initial s).read64 (frame s+16) = entry s := by
  have r := restore (m:=saved s) (frame s) 0 16 (by decide) (by decide) (entry s)
  simp [word] at r
  unfold initial
  exact ⟨r.trans (stackValues s).1,
    (restore _ 8 16 (by decide) (by decide) _).trans (stackValues s).2, readWordWrite _ _ _⟩

def localChange (s : State) (p : Word) := Contains (entry s) 56 p
def Safe (s : State) (m : Memory) := Stable (localChange s) (initial s) m

theorem beginSafe (s : State) : Safe s (initial s) := Stable.refl _ _

theorem Safe.st (h : Safe s m) : Stable (owned s) s.mem m :=
  thenWrite (widen (initialOK s) fun _ d => .inl d) (widen h fun _ d => .inr d)

theorem Safe.write (h : Safe s m) (j : Nat) (size : j+8 ≤ 56) (v : Word) :
    Safe s (m.write64 (entry s+word j) v) :=
  Stable.word h fun _ hp => (slice size hp)

theorem Safe.stack (h : Safe s m) (e : Boundary b s) (j : Nat) (size : j+8 ≤ 32) :
    m.read64 (frame s+word j) = (initial s).read64 (frame s+word j) :=
  fixed h (fun _ hp => e.stackFree _ (slice size hp))

theorem Safe.spill (h : Safe s m) (e : Boundary b s) : m.read64 (frame s+16) = entry s :=
  (h.stack e 16 (by decide)).trans (savedOK s).2.2

end Libp2p.ShellClock.ARM64.Windows
