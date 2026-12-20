import Proofs.RpcSubX86_64Pack
import Models.RpcSubX86_64Search
import Proofs.RpcSubX86_64Digest
import Proofs.RpcSubX86_64Find

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem locateName (e : Boundary rights c s) (env : DigestEnvironment c s)
    (lim : (topic c.a.q f).length ≤ 256)
    (h : Held c s t) (site : DigestSite c t) (safe : Untouched c.a (view s.mem) (view t.mem))
    (data : Contents c.a.q c.frame (view t.mem) pos f) (name : AtBytes (view t.mem) (c.frame+208) (topic c.a.q f)) (size : (view t.mem).read64 (c.frame+192) = word (topic c.a.q f).length) :
    ∃ v u, DigestRun c (topic c.a.q f) t v ∧ Segment rights c.base v (locateEvents c) u ∧
      Held c s u ∧ FindSite c u ∧ Untouched c.a (view s.mem) (view u.mem) ∧ Contents c.a.q c.frame (view u.mem) pos f ∧
      AtBytes (view u.mem) (c.frame+208) (topic c.a.q f) ∧
      (view u.mem).read64 (c.frame+192) = word (topic c.a.q f).length ∧ tagAt c.frame c.a.q f (view u.mem) ∧
      (view u.mem).read64 (c.frame+200) = Hash.digest (topic c.a.q f) := by
  obtain ⟨v,rv,hv,mv⟩ := digestCall e env h site (topic c.a.q f) lim size (AtBytes.iff.mp name)
  obtain ⟨w,rw0,hw,mw,i0,i1,i2⟩ := findArgs e hv
  obtain ⟨u,ru,hu,call,unt,beyond⟩ := toFind e hw i0 i1 i2
  refine ⟨v,u,rv,rw0.append ru,hu,call,?_,?_,?_,?_,?_,?_⟩
  · apply Untouched.trans _ unt
    rw [mw,mv]
    exact safe.trans ((workspace e).write _ 200 (by decide) (by decide) (by decide) _)
  · apply safeContents e beyond
    rw [mw,mv]
    exact data.work 200 (by decide) (by decide) _
  · refine AtBytes.congr ?_ (stay e beyond 208 _ (by omega))
    rw [mw,mv]
    exact name.congr (keepStore _ _ (separateOffsets (i:=200) (j:=208) _ (by decide) (by omega) (.inl (by decide))))
  · refine (shield e beyond 192 ⟨192,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view w.mem).read64 (c.frame+192) = word (topic c.a.q f).length
    rw [mw,mv,readAt _ c.frame 200 192 _ (by decide) (by decide) (by decide)]
    exact size
  · refine tagAt.congr ?_ lim (stay e beyond 200 264 (by decide))
    rw [mw,mv]
    exact tagWrite _ _ name lim
  · refine (shield e beyond 200 ⟨200,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view w.mem).read64 (c.frame+200) = _
    rw [mw,mv,RandomBlock.store_load]

theorem search (e : Boundary rights c s) (envHash : DigestEnvironment c s) (find : FindEnvironment rights c s)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+438)) (size : t.regs.r10 = word f.topic.size)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Search rights c f t u ∧ At c s u (c.base+547) ∧
      Untouched c.a (view s.mem) (view u.mem) ∧ Contents c.a.q c.frame (view u.mem) pos f ∧
      AtBytes (view u.mem) (c.frame+208) (topic c.a.q f) ∧ (view u.mem).read64 (c.frame+464) = index c.a.q f ∧
      (view u.mem).read64 (c.frame+192) = word (topic c.a.q f).length ∧ (view u.mem).read64 (c.frame+200) = Hash.digest (topic c.a.q f) := by
  obtain ⟨v,rv,hv,call,sv,dv,nv,lv⟩ := pack e b positive lim h size safe data
  have small : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  obtain ⟨y,w,ry,rw0,hw,site,sw,dw,nw,lw,tag,digest⟩ := locateName e envHash small hv call sv dv nv lv
  obtain ⟨u,ru,hu,mu⟩ := findCall e find hw site f (queryValid e.geometry b lim)
    (findData e.geometry (initialData e) sw lw tag)
  refine ⟨u,⟨⟨v,y,w,rv,ry,rw0,ru⟩⟩,hu,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [mu]
  · exact sw.trans ((workspace e).write _ 464 (by decide) (by decide) (by decide) _)
  · exact dw.work 464 (by decide) (by decide) _
  · exact nw.congr (keepStore _ _ (separateOffsets (i:=464) (j:=208) _ (by decide) (by omega) (.inr (by omega))))
  · exact RandomBlock.store_load _ _ _
  · rw [readAt _ c.frame 464 192 _ (by decide) (by decide) (by decide)];exact lw
  · rw [readAt _ c.frame 464 200 _ (by decide) (by decide) (by decide)];exact digest

end Libp2p.RpcSub.X86_64
