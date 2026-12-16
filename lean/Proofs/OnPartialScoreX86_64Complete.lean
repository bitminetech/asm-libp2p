import Proofs.OnPartialScoreX86_64Select
import Proofs.OnPartialScoreX86_64Score
namespace Libp2p.OnPartialScore.X86_64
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



def Done (s t : Cpu) (q : Request) := ABI s t ∧ Agrees s t q ∧ Footprint s t q

theorem close (e : Boundary r b s q) (d : Resume s t (b+153))
    (h : Stable (Rest s q) (saved s) t.mem) (same : Same s t.mem (result s q))
    (fp : t.mxcsr = nextFlags s q) :
    ∃ v, Chain r b s q t v finish ∧ Done s v q := by
  have st := allChanges h
  obtain ⟨v,part,abi,flags,zero,mem⟩ := restore e d st
  refine ⟨v,⟨v,part,rfl⟩,abi,⟨flags.trans fp,zero,?_⟩,?_⟩
  · rw [mem]
    exact same
  · rw [Footprint,mem]
    exact st

theorem unchanged (e : Boundary r b s q) (d : Live s t (b+153))
    (mem : t.mem = m) (st : Stable (SafeStack s) (saved s) m)
    (no : ¬(connected q ∧ found q)) :
    ∃ v, Chain r b s q t v finish ∧ Done s v q := by
  have ctr : t.mxcsr = s.mxcsr := d.regs.2.2.2.2.2.2.2.2.2.1
  refine close e d.resume ?_ ?_ ?_
  · rw [mem]
    exact restStack st q
  · rw [mem,result,reference,if_neg no]
    exact Same.ofScratch (scratchWrites st)
  · rw [nextFlags,if_neg no]
    exact ctr

theorem scoreFinish (e : Boundary r b s q) (good : connected q) (f : found q)
    (d : Live s t (b+105)) (mem : t.mem = located b s q) :
    ∃ v, Chain r b s q t v (scored q) ∧ Done s v q := by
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

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ ABI s t ∧ Agrees s t q ∧ Footprint s t q := by
  obtain ⟨u,p0,l,m,p,src,hh,ix⟩ := start e
  unfold Run route
  by_cases lt : index q < q.peers.count
  case neg =>
    rw [if_neg lt]
    rw [if_pos (Nat.le_of_not_lt lt)] at l
    obtain ⟨t,last,done⟩ := unchanged e l m (self _ _) (fun h => lt ((connectedIff e.valid).mp h.1).1)
    exact ⟨t,⟨u,p0,last⟩,done⟩
  rw [if_pos lt,checked]
  rw [if_neg (Nat.not_le_of_gt lt)] at l
  obtain ⟨v,p1,l1,m1,ptr1,src1,idx⟩ := checkPeer e l m lt p src hh ix
  by_cases good : connected q
  case neg =>
    rw [if_neg good]
    have ne : q.header (row q) ≠ expected q := fun h => good ((connectedIff e.valid).mpr ⟨lt,h⟩)
    rw [if_neg ne] at l1
    obtain ⟨t,last,done⟩ := unchanged e l1 m1 (self _ _) (fun h => good h.1)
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
    obtain ⟨t,last,done⟩ := unchanged e l2 m2 (locationSafe b s q) (fun h => f h.2)
    exact ⟨t,⟨u,p0,v,p1,w,call,x,piece,y,post,last⟩,done⟩

end Libp2p.OnPartialScore.X86_64
