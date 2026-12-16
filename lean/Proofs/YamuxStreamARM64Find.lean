import Proofs.YamuxStreamARM64Start
namespace Libp2p.YamuxStream.ARM64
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
theorem sameStep {ev : MuxFind.ARM64.Observation}
    (h : MuxFind.ARM64.ObservedStep b s ev t)
    (g : MuxFind.ARM64.ObservedStep b s ev u) : t = u := by
  cases h with
  | retire i _ fetch _ =>
    generalize he : (s.pc,MuxFind.ARM64.accesses s MuxFind.ARM64.instructions[i.val]) = x at g
    cases g with
    | retire j _ fetch' _ =>
      rw [Option.some.inj (fetch.symm.trans fetch')]

theorem findUnique {ev : List MuxFind.ARM64.Observation}
    (h : MuxFind.ARM64.ObservedRun b s ev t)
    (g : MuxFind.ARM64.ObservedRun b s ev u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next st _ ih =>
    cases g with
    | next st' r => cases sameStep st st'; exact ih r

theorem runFind {back side : Word} (h : Held s t)
    (k : AtCall s t (b-1008) back (ptr s) (frame s+40) m)
    (o : out t = out s) (e : MuxFind.ARM64.CallBoundary (b-1008) t (query q side)) :
    ∃ u, Piece b s q t u (.find side) ∧ Live s u back ∧
      u.mem = Memory.write64 m (out s) (lookup q side) := by
  have dis : MuxFind.ARM64.DisclosureClaim := MuxFind.ARM64.equal.disclosure
  have abi : MuxFind.ARM64.ABIClaim := MuxFind.ARM64.equal.abi
  obtain ⟨x,run,_,mem,env⟩ := dis _ _ _ e
  obtain ⟨y,run',pc,sp,live,regs⟩ := abi _ _ _ e
  cases findUnique run run'
  refine ⟨x,⟨k.state,k.input,o,k.sp,e,run⟩,⟨pc.trans k.ret,live.trans k.running,sp.trans k.sp,
    (regs 29 (by decide)).trans h.1,env.trans h.2.1,?_⟩,?_⟩
  · intro i hi ha hb hc
    exact (regs i (by simp; bv_omega)).trans (h.2.2 i hi ha hb hc)
  · change x.mem = t.mem.write64 (out t) (lookup q side) at mem
    rw [mem,k.mem,o]

theorem firstFind (e : CallBoundary b s q) :
    ∃ u v, Part b s q firstPath s u ∧ Piece b s q u v (.find q.side) ∧
      Live s v (b+60) ∧ v.mem = found s q := by
  obtain ⟨u,st,h,k,o⟩ := firstCall e
  obtain ⟨v,run,d,m⟩ := runFind h k o (e.firstEntry u k o)
  exact ⟨u,v,st,run,d,m⟩

end Libp2p.YamuxStream.ARM64
