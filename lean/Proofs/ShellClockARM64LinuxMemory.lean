import Proofs.ShellClockARM64LinuxSegments
import Models.ShellClockARM64LinuxBoundary
import Proofs.PeerEvictARM64Memory
namespace Libp2p.ShellClock.ARM64.Linux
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

def Retained (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0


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

def initial (s : State) := s.mem
theorem initialOK (s : State) : Stable (body s) s.mem (initial s) := Stable.refl _ _

def localChange (s : State) (p : Word) := Contains (entry s) 56 p
def Safe (s : State) (m : Memory) := Stable (localChange s) (initial s) m

theorem beginSafe (s : State) : Safe s (initial s) := Stable.refl _ _

theorem Safe.st (h : Safe s m) : Stable (owned s) s.mem m :=
  thenWrite (widen (initialOK s) fun _ d => .inl d) (widen h fun _ d => .inr d)

theorem Safe.write (h : Safe s m) (j : Nat) (size : j+8 ≤ 56) (v : Word) :
    Safe s (m.write64 (entry s+word j) v) :=
  Stable.word h fun _ hp => (slice size hp)

end Libp2p.ShellClock.ARM64.Linux
