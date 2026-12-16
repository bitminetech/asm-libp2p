import Proofs.ConnNewX86_64Memory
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


theorem pre1 (s : Cpu) (q : Request) :
    Stable (localBytes s) s.mem (write (saved s) (frame s+24) (word q.table.offset)) :=
  wrote (savedAll s) (fun _ a => sub 24 (by decide) a)
theorem pre2 (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (fields s q) :=
  wrote (pre1 s q) (fun _ a => sub 32 (by decide) a)
theorem pre3 (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (prepared s q) :=
  wrote (pre2 s q) (fun _ a => sub 40 (by decide) a)
theorem setupRest (s : Cpu) (q : Request) (b : Val) :
    Stable (Rest s q) (saved s) (write (prepared s q) (link s) (b+64)) := by
  apply wrote _ (fun _ h => .inl h)
  apply wrote _ (fun _ h => .inr (.inl (innerWord s 16 (by decide) h)))
  apply wrote _ (fun _ h => .inr (.inl (innerWord s 8 (by decide) h)))
  exact wrote (self _ _) (fun _ h => .inr (.inl (innerWord s 0 (by decide) h)))

theorem fixed (v : Valid q) {i : Nat} (hi : i ≤ 1992) : i ≤ q.heap.extent := by
  have := v.heap.start
  unfold HeapAlloc.Request.extent; omega

theorem readFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 1992)
    (h : Stable (localBytes s) s.mem m) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  exact h.read (fun _ a g => (e.stackApart _ (.inl g)).1 (sub i (fixed e.valid hi) a))

theorem rowFit (v : Valid q) (nz : slot q ≠ 0) {i : Nat} (lim : i+8 ≤ 1680) :
    (slot q).toNat + i + 8 ≤ q.heap.extent := by
  have := (range v (inside nz)).2
  unfold HeapAlloc.Request.extent; omega

theorem rowAddress (q : Request) (p : Word) (i : Nat) :
    p+slot q+word i = p+word ((slot q).toNat + i) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowWord (v : Valid q) (nz : slot q ≠ 0) (s : Cpu) (i : Nat) (lim : i+8 ≤ 1680)
    {a : Word} (h : Region (ptr s+slot q+word i) 8 a) : Region (ptr s) q.heap.extent a := by
  rw [rowAddress] at h
  exact sub _ (rowFit v nz lim) h


theorem slotRest (v : Valid q) (b : Val) (s : Cpu) : Stable (Rest s q) (saved s) (checked b s q) := by
  apply reserveKeeps write (Stable (Rest s q) (saved s)) _ (setupRest s q b) _ _ _ v
  · intro nz
    apply wrote (setupRest s q b)
    exact fun _ h => .inr (.inr (.inl (rowWord v nz s 0 (by decide) (by simpa [word] using h))))
  · intro nz m i h _ hi
    rw [v.layout] at hi
    exact wrote h (fun _ a => .inr (.inr (.inl (rowWord v nz s _ (by omega) a))))
  · exact fun _ h => wrote h (fun _ a => .inr (.inr (.inr a)))

theorem heapRest (v : Valid q) (b : Val) (s : Cpu) :
    Stable (Rest s q) (saved s) (buffer b s q (checked b s q)) := by
  apply heapKeeps write (Stable (Rest s q) (saved s)) v
  · exact fun _ i _ h w => wrote h (fun _ a => .inr (.inr (.inl (sub i w.1.2 a))))
  · apply wrote _ (fun _ a => .inr (.inl (innerWord s 32 (by decide) a)))
    apply wrote _ (fun _ h => .inl h)
    exact wrote (slotRest v b s) (fun _ a => .inr (.inl (innerWord s 24 (by decide) a)))

theorem readArg (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 16) :
    read m (arg s+word i) = read s.mem (arg s+word i) :=
  (allChanges h).read (fun _ a g => (e.separate _ g).2.1 (sub i hi a))

theorem checkedValue (b : Val) (s : Cpu) (q : Request) : read (checked b s q) (out s) = slot q :=
  reserveOut write read (fun m => stored m _) _

end Libp2p.ConnNew.X86_64
