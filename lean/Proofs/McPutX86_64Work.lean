import Proofs.McPutX86_64Calls
namespace Libp2p.McPut.X86_64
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
  Region (link s) 8 a ∨ Region (link s-64) 64 a ∨ ∃ j, 1560 ≤ j ∧ j < q.extent ∧ a = ptr s + word j

theorem high {p : Word} {w : Nat} (j : Nat) (lo : 1560 ≤ j) (hi : j+w ≤ q.extent)
    (hp : p = ptr s + word j) {x : Word} (a : Region p w x) : Work s q x := by
  obtain ⟨k,hk,rfl⟩ := a
  refine .inr (.inr ⟨j+k,by omega,by omega,?_⟩)
  simp only [hp,word,BitVec.ofNat_add,BitVec.add_assoc]

def retiring (b : Word) (s : Cpu) (q : Request) :=
  write (HeapFree.expected write (ptr s) q.heap (free b s (save b s (saved s))))
    (McDropTail.flag (ptr s) (dropRequest q)) 0

def origin (b : Word) (s : Cpu) (q : Request) :=
  if full q then write (retiring b s q) (ptr s+1552) (word (q.used-1)) else saved s

theorem beforeCount (e : Boundary r b s q) (f : full q) :
    Stable (Work s q) (saved s) (retiring b s q) := by
  have priv (k : Nat) (hk : k+8 ≤ 64) {x : Word}
      (g : Region (link s-64+word k) 8 x) : Work s q x :=
    .inr (.inl (sub k hk g))
  have init : Stable (Work s q) (saved s) (saved s) := self _ _
  have fit := e.valid.rowFit
  have lo : 80 ≤ stride q := by unfold stride; omega
  unfold retiring McDropTail.flag
  rw [victim e.valid f]
  apply Stable.word
  · refine heapPreserves e.valid f write (ptr s) (Stable (Work s q) (saved s)) ?_ ?_
    · exact fun _ h j hj lim _ => h.word (fun _ g => high j hj lim rfl g)
    have f0 := wrote init (p:=link s) (v:=b+38) (fun _ g => .inl g)
    have f1 := wrote f0 (p:=link s-56+32) (v:=ptr s) (fun _ g => priv 40 (by decide) (by rw [show link s-64+word 40 = link s-56+32 by unfold word;bv_omega];exact g))
    have f2 := wrote f1 (p:=link s-56+40) (v:=arg s+32) (fun _ g => priv 48 (by decide) (by rw [show link s-64+word 48 = link s-56+40 by unfold word;bv_omega];exact g))
    exact wrote f2 (fun _ g => .inr (.inl (by obtain ⟨k,hk,rfl⟩ := g; exact ⟨k,by omega,rfl⟩)))
  · exact fun _ g => high (position q+72) (by omega) (by omega)
      (by simp only [word,BitVec.ofNat_add,BitVec.add_assoc];rfl) g

def Plan (b : Word) (s : Cpu) (q : Request) (m : Mem) := Stable (Work s q) (origin b s q) m

theorem workRest (h : Stable (Work s q) (saved s) m) : Stable (Rest s q) (saved s) m := by
  refine weaken h ?_
  intro x g
  rcases g with g|g|⟨j,_,hj,eq⟩
  · exact .inl g
  · exact .inr (.inr g)
  · exact .inr (.inl ⟨j,hj,eq⟩)

theorem Plan.rest (h : Plan b s q m) (e : Boundary r b s q) : Stable (Rest s q) (saved s) m := by
  unfold Plan origin at h
  split at h
  · rename_i f
    refine chain (Stable.word (workRest (beforeCount e f)) ?_) (weaken h ?_)
    · exact fun _ g => .inr (.inl (sub 1552 (by have := e.valid.header;omega) g))
    intro x g
    rcases g with g|g|⟨j,_,hj,eq⟩
    · exact .inl g
    · exact .inr (.inr g)
    · exact .inr (.inl ⟨j,hj,eq⟩)
  · exact workRest h

theorem indexWork (v : Valid q) {j : Nat} (hj : j < 2*q.capacity)
    (h : Plan b s q m) (z : Cell) :
    Plan b s q (McDropTail.X86_64.write m (IdxDel.cell (indexBase (ptr s) q) j) z) := by
  let d := {q.deletion with slots := 2*q.capacity}
  let t : Cpu := {s with regs := {s.regs with rdi := indexBase (ptr s) q},mem := m}
  have initial := IdxDel.X86_64.initial t d
  have ch := IdxDel.X86_64.storeStable initial (i:=j) hj z
  refine chain h (weaken ch ?_)
  exact fun _ g => high q.index (by have := v.indexFit; omega) v.indexFit.2 rfl g

theorem afterDrop (e : Boundary r b s q) : Plan b s q (removed b s q) := by
  have initial : Plan b s q (origin b s q) := self _ _
  unfold removed evict
  by_cases f : full q
  · have live : (dropRequest q).used ≠ 0 := by
      change q.used ≠ 0
      have := e.valid.layout.nonempty
      unfold full at f
      omega
    rw [if_pos f, McDropTail.reference, if_neg live]
    refine erasePreserves e.valid f McDropTail.X86_64.write (indexBase (ptr s) q)
      (Plan b s q) (fun _ h _ hj z => indexWork e.valid hj h z) ?_
    rw [origin,if_pos f] at initial
    exact wrote initial (fun _ g => .inr (.inl (by obtain ⟨k,hk,rfl⟩ := g; exact ⟨k,by omega,rfl⟩)))
  · simp only [if_neg f]
    rw [origin,if_neg f] at initial
    exact initial

theorem afterAdd (e : Boundary r b s q) : Plan b s q (indexed b s q) := by
  have h := afterDrop e
  refine indexWork e.valid e.valid.add.search.last.2.1 ?_ _
  exact wrote h (fun _ g => .inl g)


end Libp2p.McPut.X86_64
