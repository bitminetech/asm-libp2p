import Proofs.ScoreDuplicateARM64Append
import Proofs.ScoreDuplicateARM64Prepare
import Proofs.ScoreDuplicateARM64Score
namespace Libp2p.ScoreDuplicate.ARM64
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


def Done (s t : State) (q : Request) := ABI s t ∧ Agrees s t q ∧ Footprint s t q

theorem close (e : CallBoundary b s q) (d : Resume s t (b+208))
    (h : Stable (Rest s q) (saved s) t.mem) (same : Same s t.mem (result s q))
    (fp : t.fpsr = nextFlags s q) :
    ∃ v, Chain b s q t v finish ∧ Done s v q := by
  have st := allChanges h
  obtain ⟨v,part,abi,flags,zero,mem⟩ := restore e d.addr d.running d.sp d.vec d.regs st (keep0 e h) (keep8 e h)
  refine ⟨v,⟨v,part,rfl⟩,abi,⟨flags.trans fp,zero,?_⟩,?_⟩
  · rw [mem]
    exact same
  · rw [Footprint,mem]
    exact ⟨st.1,st.2.2.2⟩

theorem finishLocal (e : CallBoundary b s q) (d : Live s t (b+208))
    (no : ¬accept q) (ok : ¬penalize q)
    (mem : t.mem = if record q then appendPeer Memory.write64 half (ptr s) q (saved s) else saved s) :
    ∃ v, Chain b s q t v finish ∧ Done s v q := by
  have ctr := congrArg State.fpsr d.env
  change t.fpsr = s.fpsr at ctr
  refine close e d.resume ?_ ?_ ?_
  · rw [mem]
    split
    · rename_i yes
      exact putHeader s e.valid yes.2.2
    · exact Stable.refl _ _
  · have same := (Same.ofScratch (savedAll s)).score q
    rw [mem,result]
    unfold reference at same
    rw [if_neg no,if_neg ok] at same
    exact same
  · rw [nextFlags,if_neg (not_or.mpr ⟨no,ok⟩)]
    exact ctr

theorem unchanged (e : CallBoundary b s q) (d : Live s t (b+208))
    (mem : t.mem = saved s) (nr : ¬record q) (no : ¬accept q) (ok : ¬penalize q) :
    ∃ v, Chain b s q t v finish ∧ Done s v q := by
  apply finishLocal e d no ok
  rw [if_neg nr]
  exact mem

theorem deliverFinish (e : CallBoundary b s q) (ac : accept q)
    (d : Live s t (b+104)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ v, Chain b s q t v delivered ∧ Done s v q := by
  obtain ⟨u,prep,l,m,p,src⟩ := prepareArgs e d mem r0 r5 r8
  obtain ⟨w,call,h,site⟩ := deliverCall e l m p src
  obtain ⟨x,piece,res,st,same,flags⟩ := deliverScore e ac h site
  obtain ⟨y,go,d',mem',fp⟩ := skip e res (allChanges st)
  obtain ⟨v,endPath,done⟩ := close e d' (mem' ▸ st) (mem' ▸ same) (fp.trans flags)
  exact ⟨v,⟨u,prep,w,call,x,piece,y,go,endPath⟩,done⟩

theorem invalidFinish (e : CallBoundary b s q) (ac : penalize q)
    (d : Live s t (b+132)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ v, Chain b s q t v rejectedPath ∧ Done s v q := by
  obtain ⟨u,prep,l,m,p,src⟩ := penaltyArgs e d mem r0 r5 r8
  obtain ⟨w,call,h,site⟩ := invalidCall e l m p src
  obtain ⟨x,piece,res,st,same,flags⟩ := invalidScore e ac h site
  obtain ⟨y,go,d',mem',fp⟩ := skipRejected e res (allChanges st)
  obtain ⟨v,endPath,done⟩ := close e d' (mem' ▸ st) (mem' ▸ same) (fp.trans flags)
  exact ⟨v,⟨u,prep,w,call,x,piece,y,go,endPath⟩,done⟩


end Libp2p.ScoreDuplicate.ARM64
