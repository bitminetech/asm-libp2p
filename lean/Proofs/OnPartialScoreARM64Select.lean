import Proofs.OnPartialScoreARM64Load
import Proofs.OnPartialScoreARM64Find
import Proofs.OnPartialScoreARM64Inspect
import Proofs.OnPartialScoreARM64Check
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


theorem checkPeer (e : CallBoundary b s q) (d : Live s t (b+36)) (mem : t.mem = saved s)
    (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (hh : t.readReg64 .x3 = q.handle) (ix : t.readReg64 .x4 = peer q) :
    ∃ u, Part b s q checkPath t u ∧ Live s u
      (if q.header (row q) = expected q then b+76 else b+148) ∧
      u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q := by
  obtain ⟨v,first,l,m,st,src',idx,hdr,addr⟩ := toAddress e d mem p src hh ix
  obtain ⟨v',middle,l',m',st',src2,hdr',idx',hd⟩ := loadHeader e l m st src' hdr idx addr range
  obtain ⟨w,second,k,n,st1,src1,idx1,exp,addr1⟩ := readPeer e l' m' st' src2 idx' hdr' hd
  obtain ⟨u,third,ret,more⟩ := comparePeer e k n st1 src1 idx1 exp addr1
  refine ⟨u,?_,ret,more⟩
  exact Segment.append (Segment.append (Segment.append first middle) second) third

theorem search (e : CallBoundary b s q) (good : connected q) (d : Live s t (b+76))
    (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s)
    (ix : t.readReg64 .x4 = peer q) :
    ∃ u v w, Part b s q findPath t u ∧ Piece b s q u v .find ∧
      Part b s q inspectPath v w ∧
      Live s w (if topic q = 18446744073709551615#64 then b+148 else b+104) ∧
      w.mem = located s q := by
  obtain ⟨u,pre,held,atSite,output⟩ := findCall e d mem p src ix
  obtain ⟨v,run,l,m⟩ := lookup e good held atSite output
  obtain ⟨w,last,rest⟩ := inspectTopic e l m
  exact ⟨u,v,w,pre,run,last,rest⟩

end Libp2p.OnPartialScore.ARM64
