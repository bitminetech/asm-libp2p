import Proofs.McPutX86_64Work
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

theorem headerRead (e : Boundary r b s q) (h : Stable (Work s q) n m) (i : Nat) (hi : i+8 ≤ 1560) :
    read m (ptr s+word i) = read n (ptr s+word i) := by
  have low := e.valid.header
  have fit := e.stateSpan
  apply Stable.read h
  intro a ha g
  have byte := sub i (by omega : i+8 ≤ q.extent) ha
  obtain ⟨j,hj,rfl⟩ := ha
  rcases g with l|o|⟨k,hk,lim,eq⟩
  · exact e.stackApart _ (.inr l) byte
  · exact (e.privateStack _ o).2 byte
  · change ptr s+word i+word j = ptr s+word k at eq
    unfold word at eq
    bv_omega

theorem headerInitial (e : Boundary r b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ 1560) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  have low := e.valid.header
  exact st.read (fun _ a g => e.stackApart _ g (sub i (by omega) a))

theorem Plan.header (h : Plan b s q m) (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 1552) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  rw [headerRead (n:=origin b s q) e h i (by omega),origin]
  have st : Stable (scratch s) s.mem (saved s) := weaken (two s) (fun _ a => .inl a)
  split
  · rename_i f
    refine Eq.trans ?_ ((headerRead e (beforeCount e f) i (by omega)).trans (headerInitial e st i (by omega)))
    have ch : Stable (Region (ptr s+1552) 8) (retiring b s q)
        (write (retiring b s q) (ptr s+1552) (word (q.used-1))) :=
      (self _ _).word (fun _ a => a)
    apply ch.read
    rintro _ ⟨j,hj,rfl⟩ ⟨k,hk,eq⟩
    change ptr s+word i+word j = ptr s+1552+word k at eq
    unfold word at eq
    bv_omega
  · exact headerInitial e st i (by omega)

theorem Plan.count (h : Plan b s q m) (e : Boundary r b s q) :
    read m (ptr s+1552) = word (remaining q) := by
  have moved := headerRead (n:=origin b s q) e h 1552 (by decide)
  refine moved.trans ?_
  unfold origin remaining
  split
  · exact stored _ _ _
  · exact (headerInitial e (weaken (two s) (fun _ a => .inl a)) 1552 (by decide)).trans e.fields.used

theorem Plan.record (h : Plan b s q m) (e : Boundary r b s q) (k : Nat) (hk : k+8 ≤ stride q) (v : Word) :
    Plan b s q (write m (row (ptr s) q+word k) v) := by
  have fit := e.valid.rowFit
  apply Stable.word h
  exact fun _ g => high (position q+k) (by omega) (by omega)
    (by simp only [row,word,BitVec.ofNat_add,BitVec.add_assoc]) g

end Libp2p.McPut.X86_64
