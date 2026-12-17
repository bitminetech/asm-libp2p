import Proofs.McPutARM64Calls
namespace Libp2p.McPut.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def Work (s : State) (q : Request) (a : Word) :=
  Contains (frame s-32) 32 a ∨ ∃ j, 1560 ≤ j ∧ j < q.extent ∧ a = ptr s + word j

theorem high {p : Word} {w : Nat} (j : Nat) (lo : 1560 ≤ j) (hi : j+w ≤ q.extent)
    (hp : p = ptr s + word j) {x : Word} (a : Contains p w x) : Work s q x := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := a
  refine .inr ⟨j+k,by omega,by omega,?_⟩
  simp only [hp,word,BitVec.ofNat_add,BitVec.add_assoc]

def retiring (b : Word) (s : State) (q : Request) :=
  Memory.write64 (HeapFree.expected Memory.write64 (ptr s) q.heap (free s (save b s (saved s))))
    (McDropTail.flag (ptr s) (dropRequest q)) 0

def origin (b : Word) (s : State) (q : Request) :=
  if full q then Memory.write64 (retiring b s q) (ptr s+1552) (word (q.used-1)) else saved s

theorem beforeCount (e : CallBoundary b s q) (f : full q) :
    Stable (Work s q) (saved s) (retiring b s q) := by
  have priv (k : Nat) (hk : k+8 ≤ 32) {x : Word}
      (g : Contains (frame s-32+word k) 8 x) : Work s q x :=
    .inl (subrange k hk g)
  have init : Stable (Work s q) (saved s) (saved s) := Stable.refl _ _
  have fit := e.valid.rowFit
  have lo : 80 ≤ stride q := by unfold stride; omega
  unfold retiring McDropTail.flag
  rw [victim e.valid f]
  apply Stable.word
  · refine heapPreserves e.valid f Memory.write64 (ptr s) (Stable (Work s q) (saved s)) ?_ ?_
    · exact fun _ h j hj lim _ => h.word (fun _ g => high j hj lim rfl g)
    have f0 := init.word (p:=frame s-32) (v:=frame s) (fun _ g => priv 0 (by decide) (by simpa [word] using g))
    have f8 := f0.word (p:=frame s-32+8) (v:=b+40) (fun _ g => priv 8 (by decide) g)
    have f16 := f8.word (p:=frame s-32+16) (v:=ptr s) (fun _ g => priv 16 (by decide) g)
    exact f16.word (fun _ g => priv 24 (by decide) g)
  · exact fun _ g => high (position q+72) (by omega) (by omega)
      (by simp only [word,BitVec.ofNat_add,BitVec.add_assoc];rfl) g

def Plan (b : Word) (s : State) (q : Request) (m : Memory) := Stable (Work s q) (origin b s q) m

theorem workRest (h : Stable (Work s q) (saved s) m) : Stable (Rest s q) (saved s) m := by
  refine widen h ?_
  intro x g
  rcases g with g|⟨j,_,hj,eq⟩
  · exact .inr g
  · exact .inl ⟨⟨j,hj⟩,eq⟩

theorem Plan.rest (h : Plan b s q m) (e : CallBoundary b s q) : Stable (Rest s q) (saved s) m := by
  unfold Plan origin at h
  split at h
  · rename_i f
    refine thenWrite (Stable.word (workRest (beforeCount e f)) ?_) (widen h ?_)
    · exact fun _ g => .inl (subrange 1552 (by have := e.valid.header;omega) g)
    intro x g
    rcases g with g|⟨j,_,hj,eq⟩
    · exact .inr g
    · exact .inl ⟨⟨j,hj⟩,eq⟩
  · exact workRest h

theorem indexWork (v : Valid q) {j : Nat} (hj : j < 2*q.capacity)
    (h : Plan b s q m) (z : Cell) :
    Plan b s q (Memory.write32 m (IdxDel.cell (indexBase (ptr s) q) j) z) := by
  let d := {q.deletion with slots := 2*q.capacity}
  let t := (s.setMem m).writeReg64 .x0 (indexBase (ptr s) q)
  have initial := IdxDel.ARM64.initial t d
  have ch := IdxDel.ARM64.storeStable initial (i:=j) hj z
  refine thenWrite h (widen ch ?_)
  exact fun _ g => high q.index (by have := v.indexFit; omega) v.indexFit.2 rfl g

theorem afterDrop (e : CallBoundary b s q) : Plan b s q (removed b s q) := by
  have initial : Plan b s q (origin b s q) := Stable.refl _ _
  unfold removed evict
  by_cases f : full q
  · have live : (dropRequest q).used ≠ 0 := by
      change q.used ≠ 0
      have := e.valid.layout.nonempty
      unfold full at f
      omega
    rw [if_pos f, McDropTail.reference, if_neg live]
    refine erasePreserves e.valid f Memory.write32 (indexBase (ptr s) q)
      (Plan b s q) (fun _ h _ hj z => indexWork e.valid hj h z) ?_
    rw [origin,if_pos f] at initial
    exact initial
  · simp only [if_neg f]
    rw [origin,if_neg f] at initial
    exact initial

theorem afterAdd (e : CallBoundary b s q) : Plan b s q (indexed b s q) := by
  have h := afterDrop e
  refine indexWork e.valid e.valid.add.search.last.2.1 ?_ _
  exact h


end Libp2p.McPut.ARM64
