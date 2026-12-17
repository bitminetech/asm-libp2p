import Proofs.CtlIdontwantReference
import Proofs.SeenFindTransport

namespace Libp2p.CtlIdontwant
open PbNext
open SeenFind (AtByte subrange)

structure Storage (M : Type) where
  base : Word
  ring : Word
  read : M → Word → Word
  write : M → Word → Word → M
  put : M → Word → Byte → M
  safe : M → Prop

variable {M : Type} {g : Storage M} {q : Request} {m : M} {left head : Word}

def WordTarget (g : Storage M) (q : Request) (a : Word) :=
  a = g.base+32 ∨ a = g.base+48 ∨ a = g.base+56 ∨
    ∃ h, h < q.slots ∧ (a = entry g.ring h ∨ a = entry g.ring h+8)

def ByteTarget (g : Storage M) (q : Request) (a : Word) :=
  ∃ h, h < q.slots ∧ ∃ j : Nat, j < 32 ∧ a = entry g.ring h+16+word j

structure Laws (g : Storage M) (q : Request) : Prop where
  safeWord : ∀ {m a}, g.safe m → WordTarget g q a → ∀ v, g.safe (g.write m a v)
  safeByte : ∀ {m a}, g.safe m → ByteTarget g q a → ∀ v, g.safe (g.put m a v)
  latest : ∀ (m : M) {a}, WordTarget g q a → ∀ v, g.read (g.write m a v) a = v
  other : ∀ (m : M) {a}, WordTarget g q a → ∀ v i, i < 8 → g.base+word (8*i) ≠ a →
    g.read (g.write m a v) (g.base+word (8*i)) = g.read m (g.base+word (8*i))
  otherByte : ∀ (m : M) {a}, ByteTarget g q a → ∀ v i, i < 8 →
    g.read (g.put m a v) (g.base+word (8*i)) = g.read m (g.base+word (8*i))
  apart : ∀ h, h < q.slots → ∀ i, i < 8 →
    g.base+word (8*i) ≠ entry g.ring h ∧ g.base+word (8*i) ≠ entry g.ring h+8

structure Ready (g : Storage M) (q : Request) (m : M) (left head : Word) : Prop where
  safe : g.safe m
  offset : g.read m (g.base+word (8*0)) = word q.offset
  size : g.read m (g.base+8) = word q.input.length
  slots : g.read m (g.base+16) = q.slots
  budget : g.read m (g.base+32) = left
  clock : g.read m (g.base+40) = q.heartbeat
  cursor : g.read m (g.base+48) = head

theorem Ready.setCount (r : Ready g q m left head) (l : Laws g q) :
    Ready g q (g.write m (g.base+56) (q.count+1)) left head := by
  have target : WordTarget g q (g.base+56) := .inr (.inr (.inl rfl))
  have same := l.other m target (q.count+1)
  exact ⟨l.safeWord r.safe target _,
    (same 0 (by decide) (by simp [word])).trans r.offset,
    (same 1 (by decide) (by simp [word])).trans r.size,
    (same 2 (by decide) (by simp [word])).trans r.slots,
    (same 4 (by decide) (by simp [word])).trans r.budget,
    (same 5 (by decide) (by simp [word])).trans r.clock,
    (same 6 (by decide) (by simp [word])).trans r.cursor⟩

theorem Ready.spend (r : Ready g q m left head) (l : Laws g q) :
    Ready g q (g.write m (g.base+32) (left-1)) (left-1) head := by
  have target : WordTarget g q (g.base+32) := .inl rfl
  have same := l.other m target (left-1)
  exact ⟨l.safeWord r.safe target _,
    (same 0 (by decide) (by simp [word])).trans r.offset,
    (same 1 (by decide) (by simp [word])).trans r.size,
    (same 2 (by decide) (by simp [word])).trans r.slots,
    l.latest m target _, (same 5 (by decide) (by simp [word])).trans r.clock,
    (same 6 (by decide) (by simp [word])).trans r.cursor⟩

theorem Ready.move (r : Ready g q m left head) (l : Laws g q) :
    Ready g q (g.write m (g.base+48) (bump q head)) left (bump q head) := by
  have target : WordTarget g q (g.base+48) := .inr (.inl rfl)
  have same := l.other m target (bump q head)
  exact ⟨l.safeWord r.safe target _,
    (same 0 (by decide) (by simp [word])).trans r.offset,
    (same 1 (by decide) (by simp [word])).trans r.size,
    (same 2 (by decide) (by simp [word])).trans r.slots,
    (same 4 (by decide) (by simp [word])).trans r.budget,
    (same 5 (by decide) (by simp [word])).trans r.clock,
    l.latest m target _⟩

theorem Ready.record (r : Ready g q m left head) (l : Laws g q) {h a : Word} (bound : h < q.slots)
    (pos : a = entry g.ring h ∨ a = entry g.ring h+8) (v : Word) :
    Ready g q (g.write m a v) left head := by
  have target : WordTarget g q a := .inr (.inr (.inr ⟨h,bound,pos⟩))
  have same (i : Nat) (hi : i < 8) := l.other m target v i hi (by
    rcases pos with rfl | rfl
    · exact (l.apart h bound i hi).1
    exact (l.apart h bound i hi).2)
  exact ⟨l.safeWord r.safe target _, (same 0 (by decide)).trans r.offset,
    (same 1 (by decide)).trans r.size, (same 2 (by decide)).trans r.slots,
    (same 4 (by decide)).trans r.budget, (same 5 (by decide)).trans r.clock,
    (same 6 (by decide)).trans r.cursor⟩

theorem Ready.push (r : Ready g q m left head) (l : Laws g q) {a} (ok : ByteTarget g q a) (v : Byte) :
    Ready g q (g.put m a v) left head := by
  have same := l.otherByte m ok v
  exact ⟨l.safeByte r.safe ok _, (same 0 (by decide)).trans r.offset,
    (same 1 (by decide)).trans r.size, (same 2 (by decide)).trans r.slots,
    (same 4 (by decide)).trans r.budget, (same 5 (by decide)).trans r.clock,
    (same 6 (by decide)).trans r.cursor⟩

theorem bump_bound (q : Request) (h : head < q.slots) : bump q head < q.slots := by
  unfold bump
  split <;> bv_omega

theorem entryRange (base : Word) {h slots : Word} (bound : h < slots)
    {k n : Nat} (fit : k+n ≤ 48) {a : Word} (ha : AtByte (entry base h + word k) n a) :
    AtByte base (48*slots.toNat) a := by
  have hlt := BitVec.lt_def.mp bound
  have eq : entry base h = base + word (48*h.toNat) := by
    simp [entry,word,BitVec.ofNat_mul,BitVec.add_comm,BitVec.mul_comm]
  rw [eq,BitVec.add_assoc] at ha
  unfold word at ha
  rw [← BitVec.ofNat_add] at ha
  exact subrange _ (by omega) ha

theorem separateWords (base : Word) {i j : Nat} (hi : i < 8) (hj : j < 8)
    (ne : base + word (8*i) ≠ base + word (8*j)) {a : Word}
    (inA : AtByte (base + word (8*i)) 8 a) : ¬AtByte (base + word (8*j)) 8 a := by
  obtain ⟨x,rfl⟩ := inA
  rintro ⟨y,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc] at eq
  have eq := congrArg (fun z => z-base) eq
  have cancel (a b : Word) : a + b - a = b := by bv_omega
  simp only [cancel] at eq
  unfold word at eq
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have bt := congrArg BitVec.toNat eq
  simp [Nat.mod_eq_of_lt (show 8*i+x.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8*j+y.val < 2^64 by omega)] at bt
  exact ne (by rw [show i = j by omega])


def Apart (g : Storage M) (q : Request) :=
  ∀ a, AtByte g.base 64 a → ¬AtByte g.ring (48*q.slots.toNat) a

def Within (g : Storage M) (q : Request) (a : Word) :=
  AtByte g.base 64 a ∨ AtByte g.ring (48*q.slots.toNat) a

theorem slotRegion {h : Word} (ok : h < q.slots) {a p : Word}
    (loc : p = entry g.ring h ∨ p = entry g.ring h+8) (inside : AtByte p 8 a) :
    AtByte g.ring (48*q.slots.toNat) a := by
  rcases loc with rfl | rfl
  · exact entryRange _ ok (k:=0) (n:=8) (by decide) (by simpa [word] using inside)
  exact entryRange _ ok (k:=8) (n:=8) (by decide) inside

theorem WordTarget.inside {a x : Word} (w : WordTarget g q a) (b : AtByte a 8 x) : Within g q x := by
  rcases w with rfl|rfl|rfl|⟨h,ok,loc⟩
  · exact .inl (subrange 32 (n:=8) (by decide) b)
  · exact .inl (subrange 48 (n:=8) (by decide) b)
  · exact .inl (subrange 56 (n:=8) (by decide) b)
  exact .inr (slotRegion ok loc b)

theorem ByteTarget.inside {a} (w : ByteTarget g q a) : AtByte g.ring (48*q.slots.toNat) a := by
  obtain ⟨h,bound,j,hj,rfl⟩ := w
  apply entryRange _ bound (k:=16) (n:=32) (by decide)
  exact ⟨⟨j,hj⟩,rfl⟩

theorem WordTarget.outside (d : Apart g q) {a} (w : WordTarget g q a)
    {i : Nat} (hi : i < 8) (ne : g.base+word (8*i) ≠ a) {x}
    (hx : AtByte (g.base+word (8*i)) 8 x) : ¬AtByte a 8 x := by
  rcases w with rfl|rfl|rfl|⟨h,ok,loc⟩
  · exact separateWords _ hi (j:=4) (by decide) ne hx
  · exact separateWords _ hi (j:=6) (by decide) ne hx
  · exact separateWords _ hi (j:=7) (by decide) ne hx
  exact fun ha => d _ (subrange (8*i) (n:=8) (by omega) hx) (slotRegion ok loc ha)

theorem Apart.slots (d : Apart g q) (h : Word) (ok : h < q.slots) (i : Nat) (hi : i < 8) :
    g.base+word (8*i) ≠ entry g.ring h ∧ g.base+word (8*i) ≠ entry g.ring h+8 := by
  have away := d _ ⟨⟨8*i,by omega⟩,rfl⟩
  have self : AtByte (g.base+word (8*i)) 8 (g.base+word (8*i)) := ⟨0,by simp⟩
  exact ⟨fun e => away (slotRegion ok (.inl e) self),fun e => away (slotRegion ok (.inr e) self)⟩

end Libp2p.CtlIdontwant
