import Proofs.MsTakeX86_64Segments
import Proofs.MsTakeReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩




theorem byteStable {P : Word → Prop} {m n : Mem} (h : Stable P m n) {p : Word} (inside : P p) (v : Byte) :
    Stable P m (put n p v) :=
  fun a ha => (Mem.read_write_ne n p a v (fun eq => ha (eq.symm ▸ inside))).trans (h a ha)

theorem noHeader (m : Mem) (p : Word) (i : Nat) (hi : i ≤ 160) (v : Word)
    {k : Nat} (hk : k ≤ 16) :
    (write m (p+word k) v).read (buffer p+word i) = m.read (buffer p+word i) := by
  apply IdxFind.X86_64.patchOutside
  rintro ⟨j,hj,eq⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  exact state_ne (k:=k+j) hi (by omega) eq

variable {count : Nat}

def stateBytes (s : Cpu) (q : Request) := Region (ptr s) (24+q.capacity)

theorem statePart {p : Word} (k : Nat) (fit : k+8 ≤ 24+q.capacity)
    (h : Region (ptr s+word k) 8 p) : stateBytes s q p :=
  asRegion.mp (subrange k fit (asRegion.mpr h))

theorem copyPart {k : Nat} (s : Cpu) (fit : k < q.capacity) :
    stateBytes s q (buffer (ptr s)+word k) :=
  ⟨24+k,by omega,by simp only [buffer,word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩

theorem writeStable {m n : Mem} {P : Word → Prop} (h : Stable P m n) (p v : Word)
    (ok : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := by
  unfold write
  exact h.word ok

theorem stateStable (s : Cpu) (h : Fits q count) :
    Stable (stateBytes s q) s.mem (data s q count) := by
  induction count with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    have cap := h.2
    have bound : size q n < q.capacity := by unfold size at *;omega
    rw [data,fill]
    exact writeStable (byteStable (ih (prior h)) (copyPart s bound) (byteAt q.incoming n)) (ptr s+8) (word (size q (n+1))) (fun _ z => statePart 8 (by omega) z)

theorem intoOwned {mem : Mem} (h : Stable (stateBytes s q) s.mem mem) :
    Stable (owned s q) s.mem mem :=
  fun a ha => h a (fun x => ha (.inl x))

theorem reportStable (s : Cpu) (h : Fits q count) (w : Option Nat) :
    Stable (owned s q) s.mem (finish write (data s q count) (ptr s) w) := by
  cases w with
  | none => exact intoOwned (stateStable s h)
  | some k => rw [finish]; exact intoOwned (writeStable (stateStable s h) (ptr s+16) (word k) (fun _ z => statePart 16 (by omega) z))

theorem actionPart {p : Word} (k : Nat) (fit : k+8 ≤ 40)
    (x : Region (actions s+word k) 8 p) : owned s q p :=
  .inr (asRegion.mp (subrange k fit (asRegion.mpr x)))

theorem sourceByte (e : Boundary r b s q) (h : Fits q count) (more : count < q.incoming.length) :
    (data s q count).read (source q (arg s)+word count) = byteAt q.incoming count := by
  have same := intoOwned (stateStable s h)
  refine Eq.trans (same _ ?_) (e.fields.2.2.2.2.2 count more)
  intro hx
  exact (e.separate _ hx).2.1 ⟨q.offset+count,by omega,
    by simp only [source,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem savedByte (e : Boundary r b s q) (h : Fits q count) (i : Nat) (hi : i < size q count) :
    (data s q count).read (buffer (ptr s)+word i) = byteAt (prefixBytes q count) i :=
  readFill Mem.read put write s.mem (ptr s) e.fields.2.2.2.2.1
    (by intro t a b x; by_cases eq : b = a <;> simp [put,eq])
    (fun t j hj x => noHeader t _ j hj x (k:=8) (by decide)) e.valid h i hi

theorem finalByte (e : Boundary r b s q) (h : Fits q count) (pos : 0 < size q count) (w : Word) :
    (write (data s q count) (ptr s+16) w).read (ptr s+23+word (size q count)) =
      byteAt (prefixBytes q count) (size q count-1) := by
  have := smallSize e.valid h
  rw [lastAddress _ pos]
  exact (noHeader _ _ _ (by omega) _ (k:=16) (by decide)).trans (savedByte e h _ (by omega))

theorem stillInputs (e : Boundary r b s q) (h : Fits q count) :
    (data s q count).readSize .q (actions s) = word q.capacity ∧
    (data s q count).readSize .q (actions s+16) = word q.incoming.length := by
  have st := stateStable s h
  exact ⟨(st.read (fun a ha hz => e.buffers a hz (asRegion.mp
    (subrange (n:=8) 0 (by decide) (by simpa using asRegion.mpr ha))))).trans e.fields.2.1,
    (st.read (fun a ha hz => e.buffers a hz (asRegion.mp
    (subrange (n:=8) 16 (by decide) (asRegion.mpr ha))))).trans e.fields.2.2.2.1⟩

end Libp2p.MsTake.X86_64
