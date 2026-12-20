import Proofs.RpcSubRISCV64Pack
import Models.RpcSubRISCV64Search
import Proofs.RpcSubRISCV64Digest
import Proofs.RpcSubRISCV64Find
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem locateName (e : Boundary c p s) (env : DigestEnvironment c p s)
    (lim : (topic c.a.q f).length ≤ 256)
    (h : Held c p s t) (site : DigestSite c t) (safe : Untouched c.a (view p s) (view p t))
    (data : Contents c.a.q c.frame (view p t) pos f) (name : AtBytes (view p t) (c.frame+208) (topic c.a.q f)) (size : (view p t).read64 (c.frame+192) = word (topic c.a.q f).length) :
    ∃ v u, DigestRun c p (topic c.a.q f) t v ∧ Segment c.base c.caller v (locateEvents c) u ∧
      Held c p s u ∧ FindSite c u ∧ Untouched c.a (view p s) (view p u) ∧ Contents c.a.q c.frame (view p u) pos f ∧
      AtBytes (view p u) (c.frame+208) (topic c.a.q f) ∧
      (view p u).read64 (c.frame+192) = word (topic c.a.q f).length ∧ tagAt c.frame c.a.q f (view p u) ∧
      (view p u).read64 (c.frame+200) = Hash.digest (topic c.a.q f) := by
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
    change (view p w).read64 (c.frame+192) = word (topic c.a.q f).length
    rw [mw,mv,readAt _ c.frame 200 192 _ (by decide) (by decide) (by decide)]
    exact size
  · refine tagAt.congr ?_ lim (stay e beyond 200 264 (by decide))
    rw [mw,mv]
    exact tagWrite _ _ name lim
  · refine (shield e beyond 200 ⟨200,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p w).read64 (c.frame+200) = _
    rw [mw,mv,RandomBlock.store_load]

theorem search (e : Boundary c p s) (envHash : DigestEnvironment c p s) (find : FindEnvironment c p s)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+328)) (size : t.regs.get? .x16 = some (word f.topic.size))
    (safe : Untouched c.a (view p s) (view p t)) (data : Contents c.a.q c.frame (view p t) pos f) :
    ∃ u, Search c p f t u ∧ At c p s u (c.base+404) ∧
      Untouched c.a (view p s) (view p u) ∧ Contents c.a.q c.frame (view p u) pos f ∧
      AtBytes (view p u) (c.frame+208) (topic c.a.q f) ∧ (view p u).read64 (c.frame+464) = index c.a.q f ∧
      (view p u).read64 (c.frame+192) = word (topic c.a.q f).length ∧ (view p u).read64 (c.frame+200) = Hash.digest (topic c.a.q f) := by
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

end Libp2p.RpcSub.RISCV64
