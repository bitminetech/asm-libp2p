import Proofs.OnPartialScoreARM64Select
import Proofs.OnPartialScoreARM64Score
namespace Libp2p.OnPartialScore.ARM64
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

theorem close (e : CallBoundary b s q) (d : Resume s t (b+148))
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

theorem unchanged (e : CallBoundary b s q) (d : Live s t (b+148))
    (mem : t.mem = m) (st : Stable (Contains (frame s+40) 40) (saved s) m)
    (no : ¬(connected q ∧ found q)) :
    ∃ v, Chain b s q t v finish ∧ Done s v q := by
  have ctr := congrArg State.fpsr d.env
  change t.fpsr = s.fpsr at ctr
  refine close e d.resume ?_ ?_ ?_
  · rw [mem]
    exact restStack st q
  · rw [mem,result,reference,if_neg no]
    exact Same.ofScratch (scratchWrites st)
  · rw [nextFlags,if_neg no]
    exact ctr

theorem scoreFinish (e : CallBoundary b s q) (good : connected q) (f : found q)
    (d : Live s t (b+104)) (mem : t.mem = located s q) :
    ∃ v, Chain b s q t v (scored q) ∧ Done s v q := by
  obtain ⟨u,prep,l,m,p,src⟩ := scoreBuffer e d mem
  by_cases ac : accept q
  · rw [scored,if_pos ac]
    rw [if_pos (show q.decision = 1#64 from ac)] at l
    obtain ⟨w,call,h,site⟩ := deliverCall e l m p src
    obtain ⟨x,piece,res,st,same,flags⟩ := deliverScore e good f ac h site
    obtain ⟨y,go,d',mem',fp⟩ := skip e res (allChanges st)
    obtain ⟨v,endPath,done⟩ := close e d' (mem' ▸ st) (mem' ▸ same) (fp.trans flags)
    exact ⟨v,⟨u,prep,w,call,x,piece,y,go,endPath⟩,done⟩
  · rw [scored,if_neg ac]
    rw [if_neg (show q.decision ≠ 1#64 from ac)] at l
    obtain ⟨w,call,h,site⟩ := invalidCall e l m p src
    obtain ⟨x,piece,res,st,same,flags⟩ := invalidScore e good f ac h site
    obtain ⟨v,endPath,done⟩ := close e res st same flags
    exact ⟨v,⟨u,prep,w,call,x,piece,endPath⟩,done⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ ABI s t ∧ Agrees s t q ∧ Footprint s t q := by
  obtain ⟨u,p0,l,m,p,src,hh,ix⟩ := start e
  unfold Run route
  by_cases lt : index q < q.peers.count
  case neg =>
    rw [if_neg lt]
    rw [if_pos (Nat.le_of_not_lt lt)] at l
    obtain ⟨t,last,done⟩ := unchanged e l m (Stable.refl _ _) (fun h => lt ((connectedIff e.valid).mp h.1).1)
    exact ⟨t,⟨u,p0,last⟩,done⟩
  rw [if_pos lt,checked]
  rw [if_neg (Nat.not_le_of_gt lt)] at l
  obtain ⟨v,p1,l1,m1,ptr1,src1,idx⟩ := checkPeer e l m lt p src hh ix
  by_cases good : connected q
  case neg =>
    rw [if_neg good]
    have ne : q.header (row q) ≠ expected q := fun h => good ((connectedIff e.valid).mpr ⟨lt,h⟩)
    rw [if_neg ne] at l1
    obtain ⟨t,last,done⟩ := unchanged e l1 m1 (Stable.refl _ _) (fun h => good h.1)
    exact ⟨t,⟨u,p0,v,p1,last⟩,done⟩
  rw [if_pos good,searched]
  have he : q.header (row q) = expected q := ((connectedIff e.valid).mp good).2
  rw [if_pos he] at l1
  obtain ⟨w,x,y,call,piece,post,l2,m2⟩ := search e good l1 m1 ptr1 src1 idx
  by_cases f : found q
  · rw [if_pos f]
    rw [if_neg (show topic q ≠ 18446744073709551615#64 from f)] at l2
    obtain ⟨t,last,done⟩ := scoreFinish e good f l2 m2
    exact ⟨t,⟨u,p0,v,p1,w,call,x,piece,y,post,last⟩,done⟩
  · rw [if_neg f]
    have none : topic q = 18446744073709551615#64 := Classical.byContradiction f
    rw [if_pos none] at l2
    obtain ⟨t,last,done⟩ := unchanged e l2 m2 (locationSafe s q) (fun h => f h.2)
    exact ⟨t,⟨u,p0,v,p1,w,call,x,piece,y,post,last⟩,done⟩

end Libp2p.OnPartialScore.ARM64
