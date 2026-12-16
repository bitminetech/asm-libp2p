import Proofs.StreamNewX86_64Frame
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem skipWrite {a c x : Word} (apart : ∀ y, Region a 8 y → ¬Region c 8 y) :
    read (write m c x) a = read m a := by
  have h : Stable (Region c 8) m (write m c x) := wrote (self _ _) (fun _ d => d)
  exact h.read apart

theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.extent)
    (p y : Word) (h : Region (p+word i) 8 y) : ¬Region (p+word j) 8 y := by
  obtain ⟨k,hk,rfl⟩ := h
  rintro ⟨l,hl,eq⟩
  have := v.cap
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
  omega

theorem beforeRow (e : Boundary r b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ q.streams.offset) (j : Nat) (hj : j+8 ≤ 368) (x : Word) :
    read (write m (ptr s+slot q+word j) x) (ptr s+word i) =
    read m (ptr s+word i) := by
  rw [rowAddress]
  have := (range e.valid nz).1
  exact skipWrite (apart e.valid (by omega) (rowFit e.valid nz hj) _)

theorem slotFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.streams.offset) :
    read (checked b s q) (ptr s+word i) = read s.mem (ptr s+word i) := by
  have base : read (write (prepared s q) (link s) (b+88)) (ptr s+word i) = read s.mem (ptr s+word i) :=
    (skipWrite (fun _ a g => (e.stackApart _ (.inr g)).1 (sub i (fixed e.valid (by omega)) a))).trans
      (readFixed e i (by omega) (pre3 s q))
  apply reserveKeeps write (fun n => read n (ptr s+word i) = read s.mem (ptr s+word i))
    _ base _ _ _ e.valid
  · intro nz
    have h := beforeRow (m:=write (prepared s q) (link s) (b+88)) e nz i hi 0 (by decide) (header q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans base
  · intro n m j h _ lim
    rw [tablePayload e.valid] at lim
    exact (beforeRow e n i hi (8*j) (by omega) _).trans h
  · exact fun m h => (skipWrite (fun _ a =>
      e.buffers _ (sub i (fixed e.valid (by omega)) a))).trans h

end Libp2p.StreamNew.X86_64
