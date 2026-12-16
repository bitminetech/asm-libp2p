import Proofs.GossipOutReadyARM64Segments
import Proofs.PeerEvictARM64Memory
import Proofs.GSSendSubARM64Equal
namespace Libp2p.GossipOutReady.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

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

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

abbrev peek := Memory.read64
abbrev poke := Memory.write64
theorem unchanged (m : Memory) (P : Word → Prop) : Stable P m m :=
  Stable.refl _ _

theorem kept {P : Word → Prop} {m n : Memory} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read64 (fun i hi => g _ ⟨⟨i,hi⟩,rfl⟩)

theorem changed {P : Word → Prop} {m n : Memory} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word g

theorem freshWord {m : Memory} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 128)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,BitVec.add_zero] using h)

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega




def AtPC (s t : State) (loc : Word) (m : Memory) :=
  t.pc = loc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ t.mem = m


theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 128) (hj : j+8 ≤ 128)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega



theorem packed (h : Stable (owned s q) s.mem m) (i : Nat) (v : Word) (ok : i+8 ≤ 128) :
    Stable (owned s q) s.mem (poke m (frame s+word i) v) :=
  changed h _ _ (fun _ hx => .inl (stackRange ok hx))

theorem stacked (s : State) (q : Request) : Stable (owned s q) s.mem (spills s) := by
  unfold spills
  have d := changed (unchanged s.mem (owned s q)) (frame s) (s.readReg64 .x29)
    (fun _ z => .inl (stackBase z))
  exact packed (packed (packed d 8 (s.readReg64 .lr) (by decide)) 16 (ptr s) (by decide))
    40 (input s) (by decide)

theorem peek_other {i j : Nat} (s : State) (m : Memory) (v : Word)
    (hi : i+8 ≤ 128) (hj : j+8 ≤ 128) (diff : i+8 ≤ j ∨ j+8 ≤ i) :
    peek (poke m (frame s+word j) v) (frame s+word i) = peek m (frame s+word i) :=
  freshWord v (fun _ h => apart hi hj diff h)

theorem peek_self (s : State) (m : Memory) (i : Nat) (v : Word) :
    peek (poke m (frame s+word i) v) (frame s+word i) = v :=
  readWordWrite _ _ _

structure Saved (s : State) (q : Request) (m : Memory) : Prop where
  stable : Stable (owned s q) s.mem m
  fp : peek m (frame s+word 0) = s.readReg64 .x29
  lr : peek m (frame s+word 8) = s.readReg64 .lr
  state : peek m (frame s+word 16) = ptr s
  request : peek m (frame s+word 40) = input s

theorem initialSaved (s : State) (q : Request) : Saved s q (spills s) := by
  refine ⟨stacked _ _,?_,?_,?_,?_⟩
  all_goals have zero : frame s = frame s+word 0 := (BitVec.add_zero _).symm
  all_goals
    simp only [spills]
    conv => lhs; arg 1; arg 1; arg 1; arg 1; arg 2; rw [zero]
    change peek (poke (poke (poke (poke s.mem (frame s+word 0) (s.readReg64 .x29))
      (frame s+word 8) (s.readReg64 .lr)) (frame s+word 16) (ptr s))
      (frame s+word 40) (input s)) _ = _
    simp (disch := decide) only [peek_self,peek_other]

def prepared (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  poke (poke (poke (poke (poke (poke (poke m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1) (frame s+word 112) (GSSendSub.flag (GSSendSub.wants x.sub))) (frame s+word 120) (GSSendSub.flag (GSSendSub.sends x.sub))

theorem savedPrepare (z : Saved s q m) (a : Word) (x : Entry) (xs : List Entry) :
    Saved s q (prepared s a x xs m) ∧
      peek (prepared s a x xs m) (frame s+word 24) = a+456 ∧
      peek (prepared s a x xs m) (frame s+word 32) = word xs.length := by
  have d := packed z.stable 96 a (by decide)
  have d := packed d 24 (a+456) (by decide)
  have d := packed d 32 (word xs.length) (by decide)
  have d := packed d 88 (word x.sub.push.peer) (by decide)
  have d := packed d 104 1 (by decide)
  have d := packed d 112 (GSSendSub.flag (GSSendSub.wants x.sub)) (by decide)
  have d := packed d 120 (GSSendSub.flag (GSSendSub.sends x.sub)) (by decide)
  refine ⟨⟨d,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (disch := decide) only [prepared,peek_self,peek_other,z.fp,z.lr,z.state,z.request]

theorem readRequest (e : CallBoundary b s q) (h : Stable (owned s q) s.mem m)
    (i : Nat) (hi : i+8 ≤ 40) : peek m (input s+word i) = peek s.mem (input s+word i) :=
  kept h (fun _ z hx => (e.separate _ hx).2.2 (subrange i hi z))

end Libp2p.GossipOutReady.ARM64
