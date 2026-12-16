import Proofs.SeenExpireARM64Segments
import Proofs.SeenExpireReference
import Proofs.SeenDropTailARM64Equal
namespace Libp2p.SeenExpire.ARM64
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
variable {r : Row} {rs : List Row}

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

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 48)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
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

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 48)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,BitVec.add_zero] using h)

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) := by

  unfold spills
  exact ((((((unchanged _ _).word (fun _ h => stackBase h)).word
    (fun _ h => stackRange (j:=8) (by decide) h)).word
    (fun _ h => stackRange (j:=16) (by decide) h)).word
    (fun _ h => stackRange (j:=24) (by decide) h)).word
    (fun _ h => stackRange (j:=32) (by decide) h)).word
    (fun _ h => stackRange (j:=40) (by decide) h)

def Saved (s : State) (q : Request) := Stable (edits s q) (spills s)

theorem full (st : Saved s q m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (spilled s) (fun _ z => .inl z)) (widen st (fun _ z => .inr z))

theorem adjusted (st : Saved s q m) (r : Row) :
    Saved s q (prepare Memory.write64 (arg s) r m) := st.word (fun _ z => .inl z)

theorem deleted (st : Saved s q m) (v : SeenDropTail.Valid (dropRequest q.cfg r rs))
    (d : IdxDel.Valid r.del) : Saved s q (after s q.cfg r rs m) := by
  unfold after evict SeenDropTail.reference
  rw [if_neg (by simp [dropRequest])]
  let n := (prepare Memory.write64 (arg s) r m).write64 (count s) (word rs.length)
  have hn : Saved s q n := (adjusted st r).word (fun _ z => .inr (.inl z))
  let t := {s with mem := n}
  let P := IdxDel.ARM64.owned t r.del
  have rep (i k : Nat) (xs : List IdxDel.Entry) (o : Memory) (hk : k < r.del.slots)
      (ho : Stable P n o) : Stable P n (IdxDel.repair r.del Memory.write32 (ptr s) i k o xs) := by
    induction xs generalizing i k o with
    | nil => exact IdxDel.ARM64.storeStable (s:=t) (q:=r.del) ho hk _
    | cons x xs ih =>
      rw [IdxDel.repair]
      split
      · exact ih _ _ _ (IdxDel.pos_lt d i) (IdxDel.ARM64.storeStable (s:=t) (q:=r.del) ho hk _)
      · exact ih _ _ _ hk ho
  have erase (i : Nat) (xs : List IdxDel.Entry) :
      Stable P n (IdxDel.erase r.del Memory.write32 (ptr s) i n xs) := by
    induction xs generalizing i with
    | nil => exact Stable.refl _ _
    | cons x xs ih =>
      rw [IdxDel.erase]
      split
      · exact rep _ _ _ _ (IdxDel.pos_lt d i) (Stable.refl _ _)
      · exact ih _
  refine thenWrite hn (widen (erase 0 r.del.entries) ?_)
  intro x h
  have slots : r.del.slots = 2*q.cfg.capacity := v.slots
  change Contains (ptr s) (4*r.del.slots) x at h
  rw [slots] at h
  exact .inr (.inr h)

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega




def AtPC (s t : State) (loc : Word) (m : Memory) :=
  t.pc = loc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ t.mem = m


def Params (s t : State) : Prop :=
  ptr t = ptr s ∧ arg t = arg s ∧ input t = input s ∧ count t = count s

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 48) (hj : j+8 ≤ 48)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.SeenExpire.ARM64
