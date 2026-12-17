import Models.ShellCloseARM64WindowsTrace
import Proofs.ShellCloseBounds
import Proofs.PeerEvictARM64Memory
import Proofs.ShellCloseARM64WindowsSegments
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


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

theorem slice {p x : Word} {k n c : Nat} (size : k+n ≤ c)
    (h : Contains (p+word k) n x) : Contains p c x := subrange k size h

theorem fixed {P : Word → Prop} (h : Stable P m n) {p : Word}
    (sub : ∀ x, Contains p 8 x → ¬P x) : n.read64 p = m.read64 p :=
  h.read64 (fun j hj => sub _ ⟨⟨j,hj⟩,rfl⟩)

theorem execute {xs : List (Fin 41)} {es : List Observation} {post : State → Prop}
    (h : Located b v xs ∧ trace b v xs = es ∧ post (roll b v xs)) :
    ∃ u, Single b v es u ∧ post u := by
  obtain ⟨l,tr,o⟩ := h
  subst es
  exact ⟨_,⟨l.run,fun _ g => segment_unique g l.run rfl⟩,o⟩


theorem singleAppend {xs ys : List Observation}
    (h : Single b s xs u) (g : Single b u ys v) : Single b s (xs ++ ys) v := by
  have append {p q : State} {xs ys} (first : Segment b p xs q) (next : Segment b q ys v) :
      Segment b p (xs ++ ys) v := by
    induction first with
    | stop => exact next
    | step i pc live fetch grant rest ih => exact .step i pc live fetch grant (ih next)
  have both := append h.1 g.1
  exact ⟨both,fun _ y => segment_unique y both rfl⟩

def store : Write Memory := Memory.write64

theorem storeFit {p v : Word} (h : Stable (output s) m n)
    (sub : Fits (context s) (size s).toNat p 8) :
    Stable (output s) m (store n p v) := by
  obtain ⟨j,hj,rfl⟩ := sub
  exact h.word (fun _ hit => slice hj hit)

theorem access {p : Word} (e : Boundary b s) (h : Stable (owned s) s.mem m)
    (sub : Fits (context s) (size s).toNat p 8) :
    m.canWrite p 8 = true := by
  obtain ⟨j,hj,rfl⟩ := sub
  rw [h.2.2.1]
  exact e.write j hj

theorem expand (h : Stable (output s) m n) : Stable (owned s) m n :=
  widen h (fun _ h => Or.inr h)
theorem localOnly (h : Stable (body s) m n) : Stable (owned s) m n :=
  widen h (fun _ h => Or.inl (Or.inl h))

def StateAt (b : Word) (s : State) (off : Nat) (m : Memory) (u : State) :=
  u.pc = b+word off ∧ u.status = .Running ∧ u.sp = frame s ∧ Held s u ∧ u.mem = m

def cursor (n : Nat) (p d : Word) (u : State) :=
  u.readReg64 (.gpr 6) = p ∧ u.readReg64 (.gpr 7) = word n ∧ u.readReg64 (.gpr 4) = d

def agrees (s : State) (expected actual : Memory) :=
  ∀ x, ¬stack s x → actual.cells x = expected.cells x

def saved (s : State) (m : Memory) :=
  m.read64 (frame s+16) = context s ∧ m.read64 (frame s) = s.readReg64 .x29 ∧ m.read64 (frame s+8) = s.readReg64 .lr

structure Good (s : State) (expected m : Memory) : Prop where
  stable : Stable (owned s) s.mem m
  same : agrees s expected m
  save : saved s m

theorem readAccess {p : Word} (e : Boundary b s) (h : Stable (owned s) s.mem m)
    (sub : Fits (context s) (size s).toNat p 8) :
    m.canRead p 8 = true := by
  obtain ⟨j,hj,rfl⟩ := sub
  exact h.2.1 _ _ (e.read j hj)

theorem separateBody (e : Boundary b s) {p : Word} (fit : Fits (context s) (size s).toNat p 8) :
    ∀ x, Contains p 8 x → ¬stack s x := by
  obtain ⟨k,hk,rfl⟩ := fit
  exact fun x hx h => e.stackFree _ h (slice hk hx)

theorem sameByte {x : Word} (eq : n.cells x = m.cells x) (p : Word) (v : BitVec 8) :
    (n.write8 p v).cells x = (m.write8 p v).cells x := by
  by_cases hp : x = p
  · subst p
    simp [Memory.write8,Memory.rawPerm,eq]
  · simp [Memory.write8,hp,eq]

theorem agrees.word {p v : Word} (h : agrees s m n) : agrees s (store m p v) (store n p v) := by
  intro x hx
  unfold store Memory.write64
  iterate 8 apply sameByte
  exact h x hx

theorem saved.same (e : Boundary b s) (h : saved s m) (st : Stable (output s) m n) : saved s n := by
  have eq {p : Word} (disk : ∀ x, Contains p 8 x → body s x) :
      n.read64 p = m.read64 p :=
    fixed st (fun _ hx => e.stackFree _ (Or.inl (disk _ hx)))
  unfold saved
  rw [eq (p:=frame s+16) (fun _ hx => slice (k:=16) (by decide) hx),
    eq (p:=frame s) (fun _ hx => subrange (n:=8) 0 (by decide) (by simpa using hx)),
    eq (p:=frame s+8) (fun _ hx => slice (k:=8) (by decide) hx)]
  exact h

theorem Good.word {p v : Word} (e : Boundary b s) (h : Good s m n)
    (fit : Fits (context s) (size s).toNat p 8) :
    Good s (store m p v) (store n p v) := by
  have start : Stable (output s) n n := Stable.refl _ _
  have update := storeFit (v:=v) start fit
  exact ⟨thenWrite h.stable (expand update),h.same.word,h.save.same e update⟩

end Libp2p.ShellClose.ARM64.Windows
