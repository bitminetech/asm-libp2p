import Proofs.OnPartialScoreX86_64Find
import Proofs.OnPartialScoreX86_64Inspect
import Proofs.OnPartialScoreX86_64Check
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



theorem checkPeer (e : Boundary r b s q) (d : Live s t (b+40)) (mem : t.mem = saved s)
    (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (hh : t.regs.rcx = q.handle) (ix : t.regs.rdx = peer q) :
    ∃ u, Part r b s q checkPath t u ∧ Live s u
      (if q.header (row q) = expected q then b+79 else b+153) ∧
      u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q := by
  obtain ⟨v,first,l,m,st,src',idx,hdr,addr⟩ := toAddress e d mem p src hh ix
  have hv := headerValue e range
  have gr := e.peerRowR range
  obtain ⟨w,second,k,n,st1,src1,idx1,exp,addr1⟩ := readPeer e l m st src' idx hdr addr
  obtain ⟨u,third,ret,more⟩ := comparePeer e k n st1 src1 idx1 exp addr1 hv gr
  refine ⟨u,?_,ret,more⟩
  exact Segment.append (Segment.append first second) third

theorem search (e : Boundary r b s q) (good : connected q) (d : Live s t (b+79))
    (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s)
    (ix : t.regs.rdx = peer q) :
    ∃ u v w, Part r b s q findPath t u ∧ Piece r b s q u v .find ∧
      Part r b s q inspectPath v w ∧
      Live s w (if topic q = 18446744073709551615#64 then b+153 else b+105) ∧
      w.mem = located b s q := by
  obtain ⟨u,pre,held,atSite,output⟩ := findCall e d mem p src ix
  obtain ⟨v,run,l,m⟩ := lookup e good held atSite output
  obtain ⟨w,last,rest⟩ := inspectTopic e l m
  exact ⟨u,v,w,pre,run,last,rest⟩

end Libp2p.OnPartialScore.X86_64
