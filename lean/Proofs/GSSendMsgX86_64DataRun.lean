import Proofs.GSSendMsgX86_64Data
namespace Libp2p.GSSendMsg.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (code emit encoding emit_append)

theorem dataRun (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {p src : Word} {xs : List Byte} {m : Mem}
    (h : Copying s t (b+169) src p (word xs.length) m)
    (lt : Partial b s q m) (limit : xs.length ≤ 2^30)
    (out : Offsets s.regs.rdi q p xs.length)
    (readable : ∀ i (hi : i < xs.length), r.read (src+word i) 1 ∧
      ∀ n, Partial b s q n → n.read (src+word i) = xs[i]) :
    ∃ u j, Segment r b t (dataCopies b src p xs.length) u ∧
      Copying s u (b+195) j (p+word xs.length) 0 (emit Mem.write p m xs) := by
  induction xs generalizing t m src p with
  | nil =>
    obtain ⟨u,path,final⟩ := dataEnd e h (lt.full e z nz)
    refine ⟨u,src,path,?_⟩
    simpa [word,GSRpc.word,GSAlloc.word,emit] using final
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
    obtain ⟨v,head,hv⟩ := dataStep e h (lt.full e z nz) one (writable e nz out.head) gr byte0
    rw [show word (xs.length+1)-1 = word xs.length by
      simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_sub_cancel]] at hv
    have tail := ih hv (byteStable lt out.head x) (by omega) out.rest
    obtain ⟨u,j,path,final⟩ := tail (by
      intro i hi
      have rdNext := readable (i+1) (by simp; omega)
      rw [List.getElem_cons_succ,show src+word (i+1) = src+1+word i by rw [Nat.add_comm]; simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]] at rdNext
      exact rdNext)
    refine ⟨u,j,head.append path,?_⟩
    rw [Nat.add_comm xs.length,show word (1 + xs.length) = 1 + word xs.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
    exact final

end Libp2p.GSSendMsg.X86_64
