import Proofs.FanoutMaintainMark
import Proofs.ShuffleGeometry
import Models.ShuffleBounds

namespace Libp2p.FanoutMaintain
open Arm64
open Crypto.Baseline (Region)

structure DrawInput (a : Args) (q : Shuffle.Layout) (m : Memory) : Prop where
  data : q.dataPtr = a.list
  first : q.first = 0
  count : q.count = (pool a.q).length
  drbg : q.drbg = a.drbg
  key : q.key m = a.q.key
  counter : q.counter m = a.q.counter
  contents : Candidates.Contents m.read32 a.list (pool a.q)

variable {a b : Args} {q u : Shuffle.Layout} {m t : Memory} {p x : Word} {n i : Nat}

theorem DrawInput.make (data : q.dataPtr = a.list) (first : q.first = 0)
    (count : q.count = (pool a.q).length) (drbg : q.drbg = a.drbg)
    (seed : Seed a m.read64 m.read8)
    (contents : Candidates.Contents m.read32 a.list (pool a.q)) : DrawInput a q m := by
  refine ⟨data,first,count,drbg,?_,?_,contents⟩
  · apply Vector.ext
    intro j hj
    simp only [Shuffle.Layout.key,Vector.getElem_ofFn,drbg]
    rw [seed.2 ⟨j,hj⟩]
  · unfold Shuffle.Layout.counter
    rw [drbg]
    exact seed.1

theorem DrawInput.addr (e : DrawInput a q m) (i : Nat) : q.addr i = a.item i := by
  simp [Shuffle.Layout.addr,Shuffle.Layout.start,e.first,e.data,Args.item,Candidates.cell,
    Candidates.word,Shuffle.word]

theorem DrawInput.disclosed (e : DrawInput a q m) (f : DrawInput b u t)
    (same : SamePublic a b) (empty : (retained a.q).length < goal a.q) : Shuffle.Disclosed q u m t := by
  intro i hi
  rw [e.key,e.counter,e.count,f.key,f.counter,f.count]
  rw [e.count] at hi
  exact same.order empty i hi

theorem DrawInput.result (e : DrawInput a q m) (g : Geometry a) (empty : (retained a.q).length < goal a.q)
    (h : Shuffle.Result q m t q.count) :
    t.read64 (a.drbg+32) = counterAfter a.q ∧
    ∀ i, i < limit a.q → t.read32 (a.item i) = permuted a.q i := by
  constructor
  · have hc := h.count
    rw [e.counter,e.count] at hc
    rw [counterAfter,if_pos empty,← e.drbg]
    exact hc
  · intro i hi
    have hi' := Nat.lt_of_lt_of_le hi (Nat.min_le_left (pool a.q).length (deficit a.q))
    have hv := h.values i (by rw [e.count]; exact hi')
    rw [e.key,e.counter,e.count] at hv
    rw [← e.addr]
    refine hv.trans (shuffled g.valid ?_ hi')
    intro j v eq
    unfold Shuffle.Layout.items
    rw [e.addr]
    exact e.contents j v eq

theorem containsBytes (h : (Region.mk p n).Contains x) : covers p n x := by
  change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat+n at h
  refine ⟨x.toNat-p.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  change x.toNat = (p + BitVec.ofNat 64 (x.toNat-p.toNat)).toNat
  have := x.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem DrawInput.touched (e : DrawInput a q m) (h : q.Writes x) :
    q.Scratch x ∨ covers (a.drbg+32) 8 x ∨ covers a.list (4*a.q.count) x := by
  rcases h with stack|counter|⟨j,hj,cell⟩
  · exact .inl stack
  · right; left
    rw [← e.drbg]
    exact containsBytes counter
  · right; right
    rw [e.count] at hj
    have := Nat.lt_of_lt_of_le hj (pool_bound a.q)
    have z : covers (q.addr j) 4 x := containsBytes cell
    rw [e.addr] at z
    exact covers.slice (i := 4*j) z (by omega)

end Libp2p.FanoutMaintain
