import Proofs.MuxFindX86_64Call
import Proofs.YamuxStreamX86_64Start
namespace Libp2p.YamuxStream.X86_64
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

theorem findUnique {w : MuxFind.X86_64.Rights} {stop : Val} {xs ys : List Observation}
    (h : MuxFind.X86_64.FirstReturn w b stop s xs t)
    (g : MuxFind.X86_64.FirstReturn w b stop s ys u) : t = u := by
  induction h generalizing u ys with
  | done _ pc =>
    cases g with
    | done => rfl
    | next _ before _ _ _ _ _ => exact False.elim (before pc)
  | next _ before _ fetch _ _ _ ih =>
    cases g with
    | done _ pc => exact False.elim (before pc)
    | next _ _ _ fetch' _ _ tail =>
      rw [← Option.some.inj (fetch.symm.trans fetch')] at tail
      exact ih tail

theorem findPC {w : MuxFind.X86_64.Rights} {stop : Word} {es : List Observation}
    (h : MuxFind.X86_64.FirstReturn w b stop s es t) : t.rip = stop := by
  induction h with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem runFind {back side : Word} (h : Held s t)
    (k : AtCall s t (b-976) back (ptr s) (frame s+24) m)
    (o : out t = out s) (e : MuxFind.X86_64.Boundary (findRights r) (b-976) t (query q side)) :
    ∃ u, Piece r b s q t u (.find side) ∧ Live s u back ∧
      u.mem = write m (out s) (lookup q side) := by
  obtain ⟨x,run,_,_,ms,sp,⟨a,c,d,f,g,j,_,z⟩,_,mem⟩ := MuxFind.X86_64.call e
  refine ⟨x,⟨k.state,k.input,o,k.sp,e,run⟩,⟨(findPC run).trans k.ret,ms,?_,?_⟩,?_⟩
  · rw [sp,k.sp,link]; bv_omega
  · unfold Held Kept at h
    simp only [Kept,a,c,d,f,g,j,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
    exact h
  · change x.mem = write t.mem (out t) (lookup q side) at mem
    rw [mem,k.mem,o]

theorem firstFind (e : Boundary r b s q) :
    ∃ u v, Part r b s q firstPath s u ∧ Piece r b s q u v (.find q.side) ∧
      Live s v (b+69) ∧ v.mem = found b s q := by
  obtain ⟨u,st,h,k,o⟩ := firstCall e
  obtain ⟨v,run,d,m⟩ := runFind h k o (e.firstEntry u k o)
  exact ⟨u,v,st,run,d,m⟩

end Libp2p.YamuxStream.X86_64
