import Proofs.OnDisconnectX86_64Iteration

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem drain (e : Boundary rights c s) (found : lookup c.a.q ≠ 0) (rs : List Round)
    (valid : ∀ r ∈ rs, Pick c.a.q r false)
    {before : States c.a} (env : Plan rights c s rs before)
    (h : At c s t (c.base+120)) (keep : Saved c (view t.mem))
    (prev : before (project c.a (view t.mem))) :
    ∃ xs u, Loop rights c rs t xs u ∧ At c s u (c.base+197) ∧
      closeState c c.a.q.last.request
        (rs.foldl (fun m r => closeState c r.request m) before)
        (project c.a (view u.mem)) := by
  induction rs generalizing before t with
  | nil =>
    rw [Plan] at env
    have pick : Pick c.a.q c.a.q.last true := e.geometry.finish found
    obtain ⟨x,u,run,hu,_,post⟩ := iterate e pick env h keep prev
    exact ⟨[x],u,by rw [Loop]; exact run,hu,post⟩
  | cons r rs ih =>
    rw [Plan] at env
    obtain ⟨x,v,run,hv,kv,pv⟩ := iterate e (valid r (by simp)) env.1 h keep prev
    obtain ⟨xs,u,rest,hu,post⟩ := ih (fun y hy => valid y (by simp [hy])) env.2 hv kv pv
    exact ⟨x::xs,u,by rw [Loop]; exact ⟨v,run,rest⟩,hu,post⟩

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨e,search,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,a1,_,_⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := preparePeer e ha a0 a1
  obtain ⟨d,rd,hd,site,intact,_⟩ := toSearch e hb b0 b1 b2
  have pb : Untouched c.a (view s.mem) (view b.mem) := by rw [mb]; exact pa
  obtain ⟨f,rf,hf,pf,out⟩ := invokeSearch e search hd site (pb.trans intact)
  obtain ⟨g,rg,hg,mg,g4⟩ := readPeer e hf out
  by_cases found : lookup c.a.q = 0
  · obtain ⟨v,rv,hv,mv⟩ := absentYes e hg g4 (by rw [found])
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hv
    refine ⟨(d,[]),u,⟨f,v,v,(ra.append rb).append rd,rf,rg.append rv,?_,ru⟩,
      ⟨zero,?_⟩,abi,frame⟩
    · rw [Body,if_pos found]; exact ⟨rfl,rfl⟩
    · change (result c s).2 (project c.a (view u.mem))
      rw [mu,mv,mg,result,reference,if_pos found]
      exact funext fun x => (pf x.val x.property).symm
  · have fit := e.geometry.found found
    have limit := e.geometry.peers.extentFits
    obtain ⟨v,rv,hv,mv,v4⟩ := absentNo e hg g4 (offsetNZ found (by omega))
    have pv : Untouched c.a (view s.mem) (view v.mem) := by rw [mv,mg]; exact pf
    obtain ⟨w,rw',hw,kw,pw⟩ := setup e found hv (v4.trans g4) pv
    obtain ⟨xs,y,ry,hy,post⟩ := drain e found c.a.q.secondary
      (e.geometry.drain found) (env found) hw kw (funext fun x => (pw x.val x.property).symm)
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hy
    refine ⟨(d,xs),u,⟨f,v,y,(ra.append rb).append rd,rf,rg.append rv,?_,ru⟩,
      ⟨zero,?_⟩,abi,frame⟩
    · rw [Body,if_neg found]; exact ⟨w,rw',ry⟩
    · change (result c s).2 (project c.a (view u.mem))
      rw [mu,result,reference,if_neg found]
      exact post

end Libp2p.OnDisconnect.X86_64
