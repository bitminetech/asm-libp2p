import Proofs.ScoreDuplicateX86_64Append
import Proofs.ScoreDuplicateX86_64Prepare
import Proofs.ScoreDuplicateX86_64Score
namespace Libp2p.ScoreDuplicate.X86_64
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

theorem close (e : Boundary r b s q) (d : Resume s t (b+208))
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

theorem finishLocal (e : Boundary r b s q) (d : Live s t (b+208))
    (no : ¬accept q) (ok : ¬penalize q)
    (mem : t.mem = if record q then appendPeer write half (ptr s) q (saved s) else saved s) :
    ∃ v, Chain r b s q t v finish ∧ Done s v q := by
  have ctr : t.mxcsr = s.mxcsr := d.regs.2.2.2.2.2.2.2.2.2.1
  refine close e d.resume ?_ ?_ ?_
  · rw [mem]
    split
    · rename_i yes
      exact putHeader s e.valid yes.2.2
    · exact self _ _
  · have same := (Same.ofScratch (weaken (savedAll s) (fun _ h => .inl h))).score q
    rw [mem,result]
    unfold reference at same
    rw [if_neg no,if_neg ok] at same
    exact same
  · rw [nextFlags,if_neg (not_or.mpr ⟨no,ok⟩)]
    exact ctr

theorem unchanged (e : Boundary r b s q) (d : Live s t (b+208))
    (mem : t.mem = saved s) (nr : ¬record q) (no : ¬accept q) (ok : ¬penalize q) :
    ∃ v, Chain r b s q t v finish ∧ Done s v q := by
  apply finishLocal e d no ok
  rw [if_neg nr]
  exact mem

theorem deliverFinish (e : Boundary r b s q) (ac : accept q)
    (d : Live s t (b+98)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ v, Chain r b s q t v delivered ∧ Done s v q := by
  obtain ⟨u,prep,l,m,p,src⟩ := prepareArgs e d mem r0 r5 r8
  obtain ⟨w,call,h,site⟩ := deliverCall e l m p src
  obtain ⟨x,piece,res,st,same,flags⟩ := deliverScore e ac h site
  obtain ⟨y,go,d',mem',fp⟩ := skip e res (allChanges st)
  obtain ⟨v,endPath,done⟩ := close e d' (mem' ▸ st) (mem' ▸ same) (fp.trans flags)
  exact ⟨v,⟨u,prep,w,call,x,piece,y,go,endPath⟩,done⟩

theorem invalidFinish (e : Boundary r b s q) (ac : penalize q)
    (d : Live s t (b+129)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ v, Chain r b s q t v rejectedPath ∧ Done s v q := by
  obtain ⟨u,prep,l,m,p,src⟩ := penaltyArgs e d mem r0 r5 r8
  obtain ⟨w,call,h,site⟩ := invalidCall e l m p src
  obtain ⟨x,piece,res,st,same,flags⟩ := invalidScore e ac h site
  obtain ⟨y,go,d',mem',fp⟩ := skipRejected e res (allChanges st)
  obtain ⟨v,endPath,done⟩ := close e d' (mem' ▸ st) (mem' ▸ same) (fp.trans flags)
  exact ⟨v,⟨u,prep,w,call,x,piece,y,go,endPath⟩,done⟩


end Libp2p.ScoreDuplicate.X86_64
