import Proofs.SeenAddARM64Calls
namespace Libp2p.SeenAdd.ARM64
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
  Contains (out s) 8 a ∨ ∃ j, 2008 ≤ j ∧ j < q.extent ∧ a = ptr s + word j

def origin (_b : Word) (s : State) (q : Request) :=
  if full q then Memory.write64 (ins s) (ptr s+1536) (word (q.used-1)) else ins s

def Plan (b : Word) (s : State) (q : Request) (m : Memory) := Stable (Work s q) (origin b s q) m

theorem originChanges (e : CallBoundary b s q) : Stable (Rest s q) (ins s) (origin b s q) := by
  unfold origin
  split
  · have init : Stable (Rest s q) (ins s) (ins s) :=
      Stable.refl _ _
    apply init.word
    intro x g
    exact .inl (subrange 1536 (by have := e.valid.header;omega) g)
  · exact Stable.refl _ _

theorem Plan.rest (h : Plan b s q m) (e : CallBoundary b s q) : Stable (Rest s q) (ins s) m := by
  refine thenWrite (originChanges e) (widen h ?_)
  intro x g
  rcases g with g|⟨j,_,hj,eq⟩
  · exact .inr g
  · exact .inl ⟨⟨j,hj⟩,eq⟩

theorem high {p : Word} {w : Nat} (j : Nat) (lo : 2008 ≤ j) (hi : j+w ≤ q.extent)
    (hp : p = ptr s + word j) {x : Word} (a : Contains p w x) : Work s q x := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := a
  refine .inr ⟨j+k,by omega,by omega,?_⟩
  simp only [hp,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem indexWork (v : Valid q) {j : Nat} (hj : j < 2*q.capacity)
    (h : Plan b s q m) (z : Cell) :
    Plan b s q (Memory.write32 m (IdxDel.cell (indexBase (ptr s) q) j) z) := by
  let d := {q.deletion with slots := 2*q.capacity}
  let t := (s.setMem m).writeReg64 .x0 (indexBase (ptr s) q)
  have initial := IdxDel.ARM64.initial t d
  have ch := IdxDel.ARM64.storeStable initial (i:=j) hj z
  refine thenWrite h (widen ch ?_)
  exact fun _ g => high q.index v.indexFit.1 v.indexFit.2 rfl g

theorem afterDrop (e : CallBoundary b s q) : Plan b s q (removed b s q) := by
  have initial : Plan b s q (origin b s q) := Stable.refl _ _
  unfold removed evict
  by_cases f : full q
  · have live : (dropRequest q).used ≠ 0 := by
      change q.used ≠ 0
      have := e.valid.layout.nonempty
      unfold full at f
      omega
    rw [if_pos f, SeenDropTail.reference, if_neg live]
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

theorem afterOutput (e : CallBoundary b s q) : Plan b s q (returned b s q) :=
  (afterAdd e).word (fun _ g => .inl g)

end Libp2p.SeenAdd.ARM64
