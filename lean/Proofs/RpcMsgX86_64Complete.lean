import Proofs.RpcMsgX86_64Selected

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeSearch (e : Boundary rights c s) (env : Environment rights c s)
    (parsed : fields c.a.q = some f) (present : ¬absent f)
    (h : At c s t (c.base+411)) (len : t.regs.r10 = word f.topic.size)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ xs u, Path rights c es t (searchPath c f) xs u ∧ Good c s u := by
  have need : NeedsSearch c.a.q := ⟨f,parsed,present⟩
  have b := fieldsBounded e.geometry.fit parsed
  unfold absent at present
  have positive : 0 < f.topic.size := Nat.pos_of_ne_zero (fun h => present (.inl h))
  have lim : f.topic.size ≤ 256 := Nat.le_of_not_gt (fun h => present (.inr h))
  obtain ⟨v,⟨a,d,k,ra,rd,rk,rv⟩,hv,sv,dv,nv,iv,lv,tv⟩ :=
    search e (env.digest need) (env.find need) b positive lim h len safe data
  obtain ⟨w,rw0,mw,out⟩ := decideTopic e hv iv sv
  have sw : Untouched c.a (view s.mem) (view w.mem) := by rw [mw];exact sv
  rw [searchPath]
  by_cases miss : index c.a.q f = -1
  · rw [if_pos miss] at out ⊢
    have sel : selected c.a.q = none := by simp [selected,parsed,present,miss]
    obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=es) e sel out sw
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=d) rd (Path.next (t:=k) rk (Path.next (t:=v) rv (Path.next (t:=w) rw0 run))))),good⟩
  rw [if_neg miss] at out ⊢
  by_cases off : c.a.q.topicFlags (index c.a.q f).toNat &&& 1 = 0
  · rw [if_pos off] at out ⊢
    have sel : selected c.a.q = none := by simp [selected,parsed,present,miss,off];exact fun _ => off
    obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=es) e sel out sw
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=d) rd (Path.next (t:=k) rk (Path.next (t:=v) rv (Path.next (t:=w) rw0 run))))),good⟩
  · rw [if_neg off] at out ⊢
    have sel : selected c.a.q = some f := by simp [selected,parsed,present,miss,off];exact ⟨miss,off⟩
    obtain ⟨xs,u,run,good⟩ := completeSelected (es:=es) (pos:=pos) e env sel miss b positive lim
      out.1 out.2 sw (by rw [mw];exact dv) (by rw [mw];exact nv) (by rw [mw];exact iv)
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=d) rd (Path.next (t:=k) rk (Path.next (t:=v) rv (Path.next (t:=w) rw0 run))))),good⟩

theorem completeCheck (e : Boundary rights c s) (env : Environment rights c s)
    (h : EndOfParse c s t (fields c.a.q)) (safe : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ xs u, Path rights c es t (checkPath c) xs u ∧ Good c s u := by
  cases parsed : fields c.a.q with
  | none =>
    rw [parsed,EndOfParse] at h
    rw [checkPath,parsed]
    exact completeIgnore e (by simp [selected,parsed]) h safe
  | some f =>
    rw [parsed,EndOfParse] at h
    obtain ⟨ht,pos,data⟩ := h
    obtain ⟨v,rv,mv,out⟩ := checkName e (fieldsBounded e.geometry.fit parsed) ht data
    have sv : Untouched c.a (view s.mem) (view v.mem) := by rw [mv];exact safe
    rw [checkPath,parsed]
    simp only
    by_cases bad : absent f
    · rw [if_pos bad] at out ⊢
      unfold absent at bad
      obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=es) e (by simp [selected,parsed,bad]) out sv
      exact ⟨_,u,.next (t:=v) rv run,good⟩
    · rw [if_neg bad] at out ⊢
      obtain ⟨xs,u,run,good⟩ := completeSearch (es:=es) e env parsed bad out.1 out.2 sv
        (pos:=pos) (by rw [mv];exact data)
      exact ⟨_,u,.next (t:=v) rv run,good⟩

theorem complete (rights : Rights) (c : Call) (g : Geometry c.a) :
    ∃ es, ∀ {s : Cpu}, Entry rights c s → ∃ xs u, Execution rights c s es xs u ∧ Good c s u := by
  obtain ⟨es,go⟩ := parseRun rights c 0 (c.a.q.bytes.length+1) {} g (Nat.zero_le _) (by omega)
  refine ⟨es,?_⟩
  rintro s ⟨e,env⟩
  obtain ⟨t,rt,out⟩ := gate e
  obtain ⟨v,rv,sv,done⟩ := go e env.parser out.1 out.2.1 out.2.2
  obtain ⟨xs,u,run,good⟩ := completeCheck (es:=es) e env done sv
  exact ⟨(s,t)::(t,v)::xs,u,.next (t:=t) rt (.next (t:=v) rv run),good⟩

end Libp2p.RpcMsg.X86_64
