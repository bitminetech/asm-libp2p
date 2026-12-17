import Proofs.SeenAddX86_64Calls
namespace Libp2p.SeenAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def Work (s : Cpu) (q : Request) (a : Word) :=
  Region (link s) 8 a ∨ Region (out s) 8 a ∨ ∃ j, 2008 ≤ j ∧ j < q.extent ∧ a = ptr s + word j

def origin (b : Word) (s : Cpu) (q : Request) :=
  if full q then write (write (ins s) (link s) (b+63)) (ptr s+1536) (word (q.used-1)) else ins s

def Plan (b : Word) (s : Cpu) (q : Request) (m : Mem) := Stable (Work s q) (origin b s q) m

theorem originChanges (e : Boundary r b s q) : Stable (Rest s q) (ins s) (origin b s q) := by
  unfold origin
  split
  · have init : Stable (Rest s q) (ins s) (write (ins s) (link s) (b+63)) :=
      wrote (self _ _) (fun _ h => .inl h)
    apply init.word
    intro x g
    exact .inr (.inl (sub 1536 (by have := e.valid.header;omega) g))
  · exact self _ _

theorem Plan.rest (h : Plan b s q m) (e : Boundary r b s q) : Stable (Rest s q) (ins s) m := by
  refine chain (originChanges e) (weaken h ?_)
  intro x g
  rcases g with g|g|⟨j,_,hj,eq⟩
  · exact .inl g
  · exact .inr (.inr g)
  · exact .inr (.inl ⟨j,hj,eq⟩)

theorem high {p : Word} {w : Nat} (j : Nat) (lo : 2008 ≤ j) (hi : j+w ≤ q.extent)
    (hp : p = ptr s + word j) {x : Word} (a : Region p w x) : Work s q x := by
  obtain ⟨k,hk,rfl⟩ := a
  refine .inr (.inr ⟨j+k,by omega,by omega,?_⟩)
  simp only [hp,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem indexWork (v : Valid q) {j : Nat} (hj : j < 2*q.capacity)
    (h : Plan b s q m) (z : Cell) :
    Plan b s q (SeenDropTail.X86_64.write m (IdxDel.cell (indexBase (ptr s) q) j) z) := by
  let d := {q.deletion with slots := 2*q.capacity}
  let t : Cpu := {s with regs := {s.regs with rdi := indexBase (ptr s) q},mem := m}
  have initial := IdxDel.X86_64.initial t d
  have ch := IdxDel.X86_64.storeStable initial (i:=j) hj z
  refine chain h (weaken ch ?_)
  exact fun _ g => high q.index v.indexFit.1 v.indexFit.2 rfl g

theorem afterDrop (e : Boundary r b s q) : Plan b s q (removed b s q) := by
  have initial : Plan b s q (origin b s q) := self _ _
  unfold removed evict
  by_cases f : full q
  · have live : (dropRequest q).used ≠ 0 := by
      change q.used ≠ 0
      have := e.valid.layout.nonempty
      unfold full at f
      omega
    rw [if_pos f, SeenDropTail.reference, if_neg live]
    rw [if_pos f]
    refine erasePreserves e.valid f SeenDropTail.X86_64.write (indexBase (ptr s) q)
      (Plan b s q) (fun _ h _ hj z => indexWork e.valid hj h z) ?_
    rw [origin,if_pos f] at initial
    exact initial
  · simp only [if_neg f]
    rw [origin,if_neg f] at initial
    exact initial

theorem afterAdd (e : Boundary r b s q) : Plan b s q (indexed b s q) := by
  have h := afterDrop e
  refine indexWork e.valid e.valid.add.search.last.2.1 ?_ _
  exact wrote h (fun _ g => .inl g)

theorem afterOutput (e : Boundary r b s q) : Plan b s q (returned b s q) :=
  wrote (afterAdd e) (fun _ g => .inr (.inl g))

end Libp2p.SeenAdd.X86_64
