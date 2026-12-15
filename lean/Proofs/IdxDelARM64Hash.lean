import Proofs.IdxDelARM64Bytes
import Proofs.IdxDelARM64Rounds
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem mixLoop (e : CallBoundary b s q) {x : Entry} (hx : x ∈ q.target :: q.entries)
    {h j p acc : Word} {k : Nat} {vs : List UInt8}
    (inv : Mixing s q h j x p acc vs.length t b) (st : Stable (owned s q) s.mem t.mem)
    (addr : p = row (input s) q x+8+word k) (count : k+vs.length ≤ 32)
    (data : IdxFind.Stored s.mem.read8 p (vs.map UInt8.toBitVec)) :
    ∃ u, Segment b t (hashBytes b p vs.length) u ∧
      Reducing s q h j x (vs.foldl Hash.mix acc) 0 64 u b ∧ u.mem = t.mem := by
  induction vs generalizing t acc k p with
  | nil => exact startReduce e inv st
  | cons v vs ih =>
    simp only [List.length_cons] at count
    have hk : k < 32 := by omega
    subst p
    rw [List.map_cons,IdxFind.Stored] at data
    obtain ⟨w,first,step,mw⟩ := mixByte e (n:=vs.length) (by omega)
      ((readByte e st hx k hk).trans data.1) (st.2.1 _ _ ((e.rows x hx).2 k hk)) inv st
    have addr' : row (input s) q x+8+word k+1 = row (input s) q x+8+word (k+1) := by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨u,rest,last,mu⟩ := ih step (by rwa [mw]) addr' (by omega) data.2
    exact ⟨u,first.append rest,last,mu.trans mw⟩

theorem reduceLoop (e : CallBoundary b s q) {x : Entry} {h j acc : Word} {n rem : Nat}
    (inv : Reducing s q h j x acc rem n t b) (st : Stable (owned s q) s.mem t.mem)
    (bound : rem < q.slots) (left : n ≤ 64) :
    ∃ u y, Segment b t (rounds b (arg s) n) u ∧
      Reducing s q h j x y (IdxAdd.reduce q.slots acc rem n) 0 u b ∧ u.mem = t.mem := by
  induction n generalizing acc rem t with
  | zero => exact ⟨t,acc,.stop _,inv,rfl⟩
  | succ n ih =>
    obtain ⟨w,first,step,mw⟩ := stepRound e inv st bound left
    obtain ⟨u,y,tail,last,mu⟩ := ih step (by rwa [mw]) (IdxAdd.reduced_lt acc bound) (by omega)
    exact ⟨u,y,first.append tail,last,mu.trans mw⟩

theorem hashEntry (e : CallBoundary b s q) {x : Entry} (hx : x ∈ q.target :: q.entries)
    {h j : Word} (inv : HashStart s q h j x t b) (st : Stable (owned s q) s.mem t.mem)
    (data : EntryAt s.mem.read64 s.mem.read8 (input s) q x) :
    ∃ u y, Segment b t (hashTrace b (arg s) (row (input s) q x) x) u ∧
      Reducing s q h j x y (home q x) 0 u b ∧ u.mem = t.mem := by
  obtain ⟨w,start,iw,mw⟩ := initHash e hx inv st data.1
  have size : (bytes x).length = x.length := by simp [bytes]
  have bound : x.length ≤ 32 := by simpa only [(e.valid.bounds x hx).2] using x.fits
  rw [← size] at iw
  obtain ⟨v,body,iv,mv⟩ := mixLoop e hx (vs:=bytes x) (k:=0) iw (by rwa [mw])
    (by simp [word]) (by omega) data.2
  obtain ⟨u,y,finish,iu,mu⟩ := reduceLoop e iv (by rwa [mv,mw]) e.valid.positive (by decide)
  rw [size] at body
  change Reducing s q h j x y (IdxAdd.reduce q.slots (Hash.digest (bytes x)) 0 64) 0 u b at iu
  rw [reduce_home e.valid] at iu
  exact ⟨u,y,(start.append body).append finish,iu,mu.trans (mv.trans mw)⟩

end Libp2p.IdxDel.ARM64
