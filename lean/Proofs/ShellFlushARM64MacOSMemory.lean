import Models.ShellFlushARM64MacOSTrace
import Proofs.PeerEvictARM64Memory
import Proofs.ShellFlushARM64MacOSSegments
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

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

theorem loaded (e : Boundary τ b s q l) (h : Stable (owned τ s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem slice {p x : Word} {k n c : Nat} (size : k+n ≤ c)
    (h : Contains (p+word k) n x) : Contains p c x := subrange k size h

theorem fixed {P : Word → Prop} (h : Stable P m n) {p : Word}
    (sub : ∀ x, Contains p 8 x → ¬P x) : n.read64 p = m.read64 p :=
  h.read64 (fun j hj => sub _ ⟨⟨j,hj⟩,rfl⟩)

theorem execute {xs : List (Fin 72)} {es : List Observation} {post : State → Prop}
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

def store : Memory → Word → Word → Memory := Memory.write64
def StateAt (b : Word) (s : State) (off : Nat) (m : Memory) (u : State) :=
  u.pc = b+word off ∧ u.status = .Running ∧ u.sp = frame s ∧ Held s u ∧ u.mem = m

def cursor (s : State) (n d e : Word) (u : State) :=
  u.readReg64 (.gpr 19) = context s ∧
  u.readReg64 (.gpr 20) = events s ∧
  u.readReg64 (.gpr 21) = n ∧
  u.readReg64 (.gpr 22) = d ∧
  u.readReg64 (.gpr 23) = e

def agrees (τ : Word) (s : State) (expected actual : Memory) :=
  ∀ x, ¬temporary τ s x → actual.cells x = expected.cells x

theorem sameByte {x : Word} (eq : n.cells x = m.cells x) (p : Word) (v : BitVec 8) :
    (n.write8 p v).cells x = (m.write8 p v).cells x := by
  by_cases hp : x = p
  · subst p
    simp [Memory.write8,Memory.rawPerm,eq]
  · simp [Memory.write8,hp,eq]

theorem agrees.word {p v : Word} (h : agrees τ s m n) : agrees τ s (store m p v) (store n p v) := by
  intro x hx
  unfold store Memory.write64
  iterate 8 apply sameByte
  exact h x hx

theorem unchanged {p q v : Word} (sep : ∀ a, Contains p 8 a → ¬Contains q 8 a) :
    (m.write64 q v).read64 p = m.read64 p := by
  have st : Stable (Contains q 8) m m := Stable.refl _ _
  exact fixed (st.word (fun _ h => h)) sep

theorem apart {a p : Word} {i j : Nat} (hi : i+8 ≤ 256) (hj : j+8 ≤ 256)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Contains (p+word i) 8 a) : ¬Contains (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem skipWord (p : Word) (i j : Nat) (hi : i+8 ≤ 256) (hj : j+8 ≤ 256)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (m : Memory) (v : Word) :
    (m.write64 (p+word j) v).read64 (p+word i) = m.read64 (p+word i) :=
  unchanged (fun _ hit => apart hi hj gap hit)

theorem reflStable (P : Word → Prop) (m : Memory) : Stable P m m :=
  Stable.refl _ _

theorem localOnly (h : Stable (temporary τ s) m n) : Stable (owned τ s q) m n :=
  widen h (fun _ hit => Or.inl hit)

theorem stackSlot (s : State) (j : Nat) (hj : j+8 ≤ 144) :
    ∀ x, Contains (frame s+word j) 8 x → temporary τ s x := by
  intro x h
  have addr : frame s+word j = low s + word (16+j) := by
    simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr] at h
  left
  exact slice (by omega : 16+j+8 ≤ 160) h

theorem aligned (e : Boundary τ b s q l) : (frame s).toNat%16 = 0 := by
  have := e.stackAlignment
  have := e.stackExtent
  simp only [frame,BitVec.toNat_sub,show (144 : Word).toNat = 144 by decide]
  omega

def saved (s : State) (m : Memory) :=
  m.read64 (frame s+word 0) = s.readReg64 .x29 ∧
  m.read64 (frame s+word 8) = s.readReg64 .lr ∧
  m.read64 (frame s+word 16) = s.readReg64 (.gpr 19) ∧
  m.read64 (frame s+word 24) = s.readReg64 (.gpr 20) ∧
  m.read64 (frame s+word 32) = s.readReg64 (.gpr 21) ∧
  m.read64 (frame s+word 40) = s.readReg64 (.gpr 22) ∧
  m.read64 (frame s+word 48) = s.readReg64 (.gpr 23) ∧
  m.read64 (frame s+word 56) = s.readReg64 (.gpr 24)

structure Good (τ : Word) (s : State) (q : ShellConnEvent.Request) (expected m : Memory) : Prop where
  stable : Stable (owned τ s q) s.mem m
  same : agrees τ s expected m
  save : saved s m

theorem localRead (e : Boundary τ b s q l) (h : Stable (temporary τ s) s.mem m)
    (j : Nat) (hj : j+8 ≤ 32) :
    m.read64 (context s+word j) = s.mem.read64 (context s+word j) :=
  fixed h (fun _ hit temp => e.stackFree _ temp (.inl (slice (by omega : j+8 ≤ 32+used s) hit)))

theorem headerRead (e : Boundary τ b s q l) (h : Stable (temporary τ s) s.mem m)
    (j : Nat) (hj : j+8 ≤ 24) :
    m.read64 (events s+word j) = s.mem.read64 (events s+word j) := by
  have := e.valid.header
  have high := e.valid.within
  unfold ShellConnEvent.Request.cursor at high
  exact fixed h (fun _ hit temp => e.stackFree _ temp (.inr (slice (by omega : j+8 ≤ q.extent) hit)))

end Libp2p.ShellFlush.ARM64.MacOS
