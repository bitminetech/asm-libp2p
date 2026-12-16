import Proofs.ConnNewX86_64Start
namespace Libp2p.ConnNew.X86_64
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

theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.heap.extent)
    (p y : Word) (h : Region (p+word i) 8 y) : ¬Region (p+word j) 8 y := by
  obtain ⟨k,hk,rfl⟩ := h
  rintro ⟨l,hl,eq⟩
  have := v.heap.extent
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [HeapAlloc.exactWord (by omega),HeapAlloc.exactWord (by omega)] at g
  omega

theorem throughHeap (e : Boundary r b s q) (a : Word)
    (stack : ∀ y, Region a 8 y → ¬scratch s y)
    (state : ∀ i, HeapWord q i → ∀ y, Region a 8 y → ¬Region (ptr s+word i) 8 y) :
    read (buffer b s q m) a = read m a := by
  apply heapKeeps write (fun n => read n a = read m a) e.valid
  · exact fun _ i _ h w => (skipWrite (state i w)).trans h
  · exact (skipWrite (fun _ h g => stack _ h (.inl (sub 56 (by decide) g)))).trans
      ((skipWrite (fun _ h g => stack _ h (.inr g))).trans
        (skipWrite (fun _ h g => stack _ h (.inl (sub 48 (by decide) g)))))

theorem heapValue (e : Boundary r b s q) :
    read (buffer b s q m) (frame s+56) = rx q := by
  apply heapKeeps write (fun n => read n (frame s+56) = rx q) e.valid
  · intro n i x h w
    exact (skipWrite (fun _ a g => (e.stackApart _ (.inl (sub 56 (by decide) a))).1
      (sub i w.1.2 g))).trans h
  · exact stored _ _ _

theorem heapSlot (e : Boundary r b s q) :
    read (buffer b s q (checked b s q)) (out s) = slot q := by
  refine (throughHeap e _ ?_ ?_).trans (checkedValue b s q)
  · exact fun _ a g => (e.stackApart _ g).2 a
  · exact fun i h _ a g => e.buffers _ (sub i h.1.2 g) a

theorem heapHeader (e : Boundary r b s q) (nz : slot q ≠ 0) :
    read (buffer b s q (checked b s q)) (ptr s+slot q) = header q := by
  have inRow : ∀ a, Region (ptr s+slot q) 8 a → Region (ptr s) q.heap.extent a :=
    fun _ h => rowWord e.valid nz s 0 (by decide) (by simpa [word] using h)
  have row := range e.valid (inside nz)
  have base : ptr s+slot q = ptr s+word (slot q).toNat := by simp [word]
  refine (throughHeap e _ (fun _ a g => (e.stackApart _ g).1 (inRow _ a)) ?_).trans ?_
  · intro i w a g h
    rw [base] at g
    rcases w.2 with w1|w1
    · exact apart e.valid (i:=i) (j:=(slot q).toNat) (by omega)
        (by simpa using rowFit e.valid nz (i:=0) (by decide)) _ _ h g
    · exact apart e.valid (i:=(slot q).toNat) (by omega) w.1.2 _ _ g h
  apply reserveHead write read _ nz (stored _ _)
  · intro n i lo hi
    rw [e.valid.layout] at hi
    apply skipWrite
    rw [rowAddress,base]
    exact apart e.valid (by omega) (rowFit e.valid nz (by omega)) _
  · exact fun n => skipWrite (fun _ h => e.buffers _ (inRow _ h))

theorem beforeRow (e : Boundary r b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ 1592) (j : Nat) (hj : j+8 ≤ 1680) (x : Word) :
    read (write m (ptr s+slot q+word j) x) (ptr s+word i) =
    read m (ptr s+word i) := by
  rw [rowAddress]
  have := (range e.valid (inside nz)).1
  exact skipWrite (apart e.valid (by omega) (rowFit e.valid nz hj) _)

theorem slotFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 1592) :
    read (checked b s q) (ptr s+word i) = read s.mem (ptr s+word i) := by
  have base : read (write (prepared s q) (link s) (b+64)) (ptr s+word i) = read s.mem (ptr s+word i) :=
    (skipWrite (fun _ a g => (e.stackApart _ (.inr g)).1 (sub i (fixed e.valid (by omega)) a))).trans
      (readFixed e i (by omega) (pre3 s q))
  apply reserveKeeps write (fun n => read n (ptr s+word i) = read s.mem (ptr s+word i))
    _ base _ _ _ e.valid
  · intro nz
    have h := beforeRow (m:=write (prepared s q) (link s) (b+64)) e nz i hi 0 (by decide) (header q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans base
  · intro n m j h _ lim
    rw [e.valid.layout] at lim
    exact (beforeRow e n i hi (8*j) (by omega) _).trans h
  · exact fun m h => (skipWrite (fun _ a =>
      e.buffers _ (sub i (fixed e.valid (by omega)) a))).trans h

theorem heapFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 1592) :
    read (buffer b s q (checked b s q)) (ptr s+word i) = read s.mem (ptr s+word i) := by
  refine (throughHeap e _ ?_ ?_).trans (slotFixed e i hi)
  · exact fun _ a g => (e.stackApart _ g).1 (sub i (fixed e.valid (by omega)) a)
  · intro j w
    have := e.valid.heap.start
    have := w.2
    exact apart e.valid (by omega) w.1.2 _


end Libp2p.ConnNew.X86_64
