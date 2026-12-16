import Proofs.GSSendGraftARM64Copy
namespace Libp2p.GSSendGraft.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

theorem copyRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {p src : Word} {xs : List Byte} {m : Memory}
    (h : Copying s t (b+232) src p (word xs.length) m)
    (lt : Partial b s q m) (limit : xs.length ≤ 256)
    (out : Offsets (ptr s) q p xs.length)
    (readable : ∀ i (hi : i < xs.length), s.mem.canRead (src+word i) 1 = true ∧
      ∀ n, Partial b s q n → n.read8 (src+word i) = xs[i]) :
    ∃ u j d, Segment b t (copies b src p xs.length) u ∧
      Copying s u (b+260) j d 0 (emit Memory.write8 p m xs) := by
  induction xs generalizing t m src p with
  | nil =>
    obtain ⟨u,path,final⟩ := copyEnd e h (lt.full e z nz)
    exact ⟨u,src,p,path,final⟩
  | cons x xs ih =>
    simp only [List.length_cons] at limit h out ⊢
    have one : word (xs.length+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word,GSRpc.word,GSAlloc.word] at this
      omega
    have rd := readable 0 (by simp)
    have byte0 := rd.2 m lt
    have gr := rd.1
    simp [word,GSRpc.word,GSAlloc.word] at gr byte0
    obtain ⟨v,head,hv⟩ := copyStep e h (lt.full e z nz) one (writable e nz out.head) gr byte0
    rw [show word (xs.length+1)-1 = word xs.length by
      simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_sub_cancel]] at hv
    have tail := ih hv (byteStable lt out.head x) (by omega) out.rest
    obtain ⟨u,j,d,path,final⟩ := tail (by
      intro i hi
      have rdNext := readable (i+1) (by simp; omega)
      rw [List.getElem_cons_succ,show src+word (i+1) = src+1+word i by rw [Nat.add_comm]; simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]] at rdNext
      exact rdNext)
    exact ⟨u,j,d,head.append path,final⟩

end Libp2p.GSSendGraft.ARM64
