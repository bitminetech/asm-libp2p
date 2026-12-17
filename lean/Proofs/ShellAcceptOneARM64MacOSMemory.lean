import Proofs.ShellAcceptOneARM64MacOSSegments
import Models.ShellAcceptOneARM64MacOSBoundary
import Proofs.PeerEvictARM64Memory
import Proofs.ShellPrepareARM64Equal
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}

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

theorem loaded (e : Boundary τ b s) (h : Stable (owned τ s) s.mem n) : HasImage b n :=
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

def savedPair (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

def saved (s : State) :=
  (savedPair s).write64 (frame s+16) (context s)

theorem pairOK (s : State) : Stable (body s) s.mem (savedPair s) := by
  have h := Stable.refl (body s) s.mem
  refine (h.word (p:=frame s) (v:=s.readReg64 .x29) ?_).word ?_
  · exact fun _ a => (subrange (n:=8) 0 (by decide) (by simpa using a))
  · exact fun _ a => (subrange 8 (by decide) a)

theorem saveOK (s : State) : Stable (body s) s.mem (saved s) :=
  (pairOK s).word (fun _ a => subrange 16 (by decide) a)

theorem restore (p : Word) (i j : Nat) (hi : i+8 ≤ j) (hj : j+8 ≤ 32) (x : Word) :
    (m.write64 (p+word j) x).read64 (p+word i) = m.read64 (p+word i) := by
  have h := (Stable.refl (Contains (p+word j) 8) m).word (p:=p+word j) (v:=x) (fun _ e => e)
  exact h.read64 (fun k hk => apart (i:=i) (j:=j) (p:=p) (by omega) (by omega) (.inl hi) ⟨⟨k,hk⟩,rfl⟩)

theorem stackValues (s : State) :
    (saved s).read64 (frame s) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+8) = s.readReg64 .lr := by
  unfold saved savedPair
  have zero : frame s + word 0 = frame s := BitVec.add_zero _
  have r (m : Memory) (j : Nat) (hj : 8 ≤ j) (le : j+8 ≤ 32) (v : Word) :
      (m.write64 (frame s+word j) v).read64 (frame s) = m.read64 (frame s) := by
    simpa only [zero] using restore (m:=m) (frame s) 0 j hj le v
  exact ⟨(r _ 16 (by decide) (by decide) _).trans
    ((r _ 8 (by decide) (by decide) _).trans (readWordWrite _ _ _)),
    (restore (frame s) 8 16 (by decide) (by decide) _).trans (readWordWrite _ _ _)⟩

def Saved (snapshot : Memory) (τ : Word) (s : State) (m : Memory) :=
  Stable (owned τ s) s.mem m ∧ m.read64 (slot s) = context s ∧
  m.read64 (frame s) = s.readReg64 .x29 ∧ m.read64 (frame s+8) = s.readReg64 .lr ∧
  PeerEq s snapshot m

theorem startSaved (e : Boundary τ b s) : Saved s.mem τ s (saved s) :=
  ⟨widen (saveOK s) (fun _ a => .inl a),readWordWrite _ _ _,(stackValues s).1,(stackValues s).2,
    fun _ hp => (saveOK s).2.2.2 _ (fun hit => e.stackFree _ hit (.inr hp))⟩

theorem Saved.transition (e : Boundary τ b s) (h : Saved snapshot τ s m) (g : Stable (allowedWrites τ s) m n)
    {next : Memory} (peer : PeerEq s next n) :
    Saved next τ s n := by
  have same (j : Nat) (hj : j+8 ≤ 32) :
      n.read64 (frame s+word j) = m.read64 (frame s+word j) := by
    refine g.read64 ?_
    intro k hk
    exact e.stackFree _ (subrange (n:=8) j hj ⟨⟨k,hk⟩,rfl⟩)
  have zero := same 0 (by decide)
  simp [word] at zero
  exact ⟨thenWrite h.1 (widen g (fun _ a => .inr a)),(same 16 (by decide)).trans h.2.1,
    zero.trans h.2.2.1,(same 8 (by decide)).trans h.2.2.2.1,peer⟩

theorem held (e : Boundary τ b s) (g : Stable (work τ s) m n) :
    n.read64 (context s) = m.read64 (context s) :=
  g.read64 fun j hj => (e.independent _ ⟨⟨j,hj⟩,rfl⟩).2

theorem geometry (e : Boundary τ b s) :
    (frame s).toNat % 16 = 0 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  rw [frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
  change (s.sp.toNat - 32) % 16 = 0
  omega


theorem Saved.next (e : Boundary τ b s) (h : Saved snapshot τ s m) (g : Stable (transient τ s) m n) :
    Saved snapshot τ s n :=
  h.transition e (widen g (fun _ a => .inl a))
    (fun p hp => (g.2.2.2 _ (e.buffers p hp)).trans (h.2.2.2.2 _ hp))

def Stored (snapshot : Memory) (τ : Word) (s : State) (m : Memory) (fd : Word) :=
  Saved snapshot τ s m ∧ m.read64 (context s) = fd

theorem Saved.store (e : Boundary τ b s) (h : Saved snapshot τ s m) (value : Word) :
    Stored snapshot τ s (m.write64 (context s) value) value :=
  ⟨h.next e ((Stable.refl (transient τ s) m).word
    (fun _ a => .inl a)),readWordWrite _ _ _⟩

theorem Saved.work (e : Boundary τ b s) (h : Saved snapshot τ s m) (g : Stable (work τ s) m n) :
    Saved snapshot τ s n :=
  h.next e (widen g (fun _ a => .inr a))

theorem Stored.work (e : Boundary τ b s) (h : Stored snapshot τ s m fd) (g : Stable (work τ s) m n) :
    Stored snapshot τ s n fd :=
  ⟨h.1.work e g,(held e g).trans h.2⟩

theorem source {p : Word} (e : Boundary τ b s) (h : Stable (owned τ s) s.mem n)
    (hp : p ∈ options s) : n.read64 p = s.mem.read64 p :=
  h.read64 fun j hj hs => e.sources p hp _ ⟨⟨j,hj⟩,rfl⟩ hs

def Retained (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 28 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

end Libp2p.ShellAcceptOne.ARM64.MacOS
