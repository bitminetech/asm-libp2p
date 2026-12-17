import Reference.ShellInit
import Proofs.ShellLayoutReference

namespace Libp2p.ShellInit
open ShellLayout

def Fits (c : Word) (len : Nat) (a : Word) (n : Nat) : Prop :=
  ∃ i, i + n ≤ len ∧ a = c + word i

def Span (c : Word) (len : Nat) (a d : Word) (n : Nat) :=
  Fits c len a (n * d.toNat)

theorem Span.first {c a d : Word} {len n j : Nat} (h : Span c len a d (n+1))
    (hj : j+8 ≤ d.toNat) : Fits c len (a+word j) 8 := by
  obtain ⟨i,hi,rfl⟩ := h
  rw [Nat.succ_mul] at hi
  exact ⟨i+j, by omega, by simp [BitVec.add_assoc,word,BitVec.ofNat_add]⟩

theorem Span.next {c a d : Word} {len n : Nat} (h : Span c len a d (n+1)) :
    Span c len (a+d) d n := by
  obtain ⟨i,hi,rfl⟩ := h
  rw [Nat.succ_mul] at hi
  exact ⟨i+d.toNat, by omega, by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

structure Room (c size : Word) (p : Params) : Prop where
  ok : valid p
  fits : required p ≤ size.toNat

theorem Room.space {c size : Word} {p : Params} (h : Room c size p) :
    264 ≤ size.toNat := by
  have h := h.fits
  unfold required contextBytes ShellSize.contextBytes at h
  dsimp at h
  omega

theorem Room.fixed {c size : Word} {p : Params} (h : Room c size p) :
    Span c size.toNat (c+40) 8 28 := by
  exact ⟨40,h.space,rfl⟩

theorem Room.records {c size : Word} {p : Params} (h : Room c size p) :
    32 ≤ (stride p).toNat ∧ (stride p).toNat % 8 = 0 ∧
    Span c size.toNat (c + entriesOffset p) (stride p) p.capacity.toNat := by
  have hbuf := h.ok.2.2.2
  have step : (stride p).toNat = 32 + 8 * ((p.buffer.toNat+7)/8) := by
    rw [stride, rounded_eq p h.ok, BitVec.toNat_add,BitVec.toNat_ofNat]
    change (_ + 32) % _ = _
    omega
  have addr : entriesOffset p = word (264 + 16 * (24 + p.capacity.toNat)) := by
    simp [word, entriesOffset, pollOffset, BitVec.ofNat_add, BitVec.ofNat_mul,
      BitVec.add_comm, BitVec.mul_comm]
  refine ⟨by omega, by omega, _, ?_, by rw [addr]⟩
  rw [step]
  exact h.fits

theorem counter (n : Nat) (h : n+1 ≤ 65536) :
    word (n+1) - 1 = word n ∧ (word n = 0 ↔ n = 0) := by
  constructor
  · simp [word,BitVec.ofNat_add,BitVec.add_sub_cancel]
  · constructor
    · intro eq
      have hz := congrArg BitVec.toNat eq
      simp [word] at hz
      omega
    · rintro rfl
      rfl

def scan {M : Type} (f : M → Word → M) (d : Word) : Nat → M → Word → M
  | 0, m, _ => m
  | n+1, m, a => scan f d n (f m a) (a+d)

theorem events_length {E : Type} {observe : Word → List E} {k : Nat}
    (len : ∀ a, (observe a).length = k) (d : Word) (n : Nat) (a : Word) :
    (events observe d n a).length = n*k := by
  induction n generalizing a with
  | zero => simp [events]
  | succ n ih => rw [events,List.length_append,len,ih,Nat.succ_mul,Nat.add_comm]

theorem slot_scan {M : Type} (put : Write M) (n : Nat) (m : M) (a : Word) :
    scan (fun m a => put m a noneSocket) 8 n m a = slots put n m a := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => rw [scan,slots,ih]

theorem entry_scan {M : Type} (put : Write M) (d : Word) (n : Nat) (m : M) (a : Word) :
    scan (entryAt put) d n m a = entries put d n m a := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => rw [scan,entries,ih]

/-- Every nonempty span executes one iteration and decreases the public counter.
    The invariant carries the complete memory between iterations. -/
theorem sweep {M S E : Type} {c d : Word} {len : Nat}
    {f : M → Word → M} {observe : Word → List E} {run : S → List E → S → Prop}
    {inv : Nat → M → Word → S → Prop} {done : M → S → Prop}
    (append : ∀ {s u t xs ys}, run s xs u → run u ys t → run s (xs ++ ys) t)
    (step : ∀ {n m a s}, n+1 ≤ 65536 → Span c len a d (n+1) → inv (n+1) m a s →
      ∃ t, run s (observe a) t ∧
        (if n = 0 then done (f m a) t else inv n (f m a) (a+d) t))
    {n m a s} (positive : 1 ≤ n) (limit : n ≤ 65536) (span : Span c len a d n)
    (start : inv n m a s) :
    ∃ t, run s (events observe d n a) t ∧ done (scan f d n m a) t := by
  induction n generalizing s a m with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,r,h⟩ := step limit span start
    rw [events,scan]
    split at h
    · subst n
      rw [events,List.append_nil,scan]
      exact ⟨_,r,h⟩
    · obtain ⟨t,g,z⟩ := ih (by omega) (by omega) span.next h
      exact ⟨_,append r g,z⟩

end Libp2p.ShellInit
