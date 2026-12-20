import Proofs.RpcPartialRISCV64Publish
import Proofs.RpcPartialRISCV64Start
import Proofs.RpcPartialRISCV64Decode
import Requirements.RpcPartialRISCV64Execution
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeIgnore (e : Boundary c p s) (sel : selected c.a.q = none)
    (h : At c p s t (c.base+752)) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ xs u, Path c p es t (ignorePath c) xs u ∧ Good c p s u := by
  obtain ⟨v,rv,hv,mv⟩ := ignorePacket e h safe
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e hv
  refine ⟨_,u,.next (t:=v) rv (.next (t:=u) ru (.done u)),⟨?_,?_⟩,abi,frame⟩
  · rw [status,sel];exact ret
  · change Untouched c.a (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q (view p s)) (view p u)
    rw [mu,reference,sel];exact mv

theorem completeAction (e : Boundary c p s) (env : Environment c p s)
    (sel : selected c.a.q = some f) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+560)) (safe : Untouched c.a (view p s) (view p t)) (data : Payload c.a.q c.frame (view p t) f) :
    ∃ xs u, Path c p es t (reservePath c f) xs u ∧ Good c p s u := by
  obtain ⟨v,w,y,rv,rw0,ry,out⟩ := reserve e (env.reserve _ sel) b lim h safe data
  by_cases fits : ShellEvent.Fits (action c.a.q f)
  · rw [if_pos fits] at out
    obtain ⟨hy,sy,dy,py⟩ := out
    obtain ⟨d,rd,hd,md⟩ := emit e b positive lim fits hy dy py sy
    obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e hd
    rw [reservePath,if_pos fits]
    refine ⟨_,u,(Path.next (t:=v) rv (Path.next (t:=w) rw0 (Path.next (t:=y) ry (Path.next (t:=d) rd (Path.next (t:=u) ru (.done u)))))),⟨?_,?_⟩,abi,frame⟩
    · simp only [status,sel,ActionReserve.status,ShellEvent.status,if_pos fits];exact ret
    · change Untouched c.a (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q (view p s)) (view p u)
      simp only [mu,reference,sel,if_pos fits];exact md
  · rw [if_neg fits] at out
    obtain ⟨hy,sy,status0⟩ := out
    obtain ⟨u,ru,abi,ret,frame,mu⟩ := shortReturn e hy status0
    rw [reservePath,if_neg fits]
    refine ⟨_,u,(Path.next (t:=v) rv (Path.next (t:=w) rw0 (Path.next (t:=y) ry (Path.next (t:=u) ru (.done u))))),⟨?_,?_⟩,abi,frame⟩
    · simp only [status,sel,ActionReserve.status,ShellEvent.status,if_neg fits];exact ret
    · change Untouched c.a (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q (view p s)) (view p u)
      simp only [mu,reference,sel,if_neg fits];exact sy

theorem completeSearch (e : Boundary c p s) (env : Environment c p s) (on : ¬off c.a.q)
    (parsed : fields c.a.q = some f) (present : ¬absent f)
    (h : At c p s t (c.base+360)) (len : t.regs.get? .x16 = some (word f.topic.size))
    (safe : Untouched c.a (view p s) (view p t)) (data : Contents c.a.q c.frame (view p t) pos f) :
    ∃ xs u, Path c p es t (searchPath c f) xs u ∧ Good c p s u := by
  have need : NeedsSearch c.a.q := ⟨on,f,parsed,present⟩
  have b := fieldsBounded e.geometry.fit parsed
  have group : f.group.start ≠ 0 := fun h => present (.inl h)
  have positive : 0 < f.topic.size := Nat.pos_of_ne_zero (fun h => present (.inr (.inl h)))
  have lim : f.topic.size ≤ 256 := Nat.le_of_not_gt (fun h => present (.inr (.inr h)))
  obtain ⟨v,⟨a,d,k,ra,rd,rk,rv⟩,hv,sv,dv,nv,iv⟩ :=
    search e (env.digest need) (env.find need) b positive lim h len safe data
  obtain ⟨w,rw0,sw,out⟩ := delivery e b group positive lim hv sv dv nv iv
  have sel : selected c.a.q = (some f).filter (publish c.a.q) := by
    rw [selected,if_neg (show ¬(c.a.q.enabled = 0 ∨ c.a.q.capability &&& 64 = 0) from on),parsed]
  by_cases keep : publish c.a.q f = true
  · rw [if_pos keep] at out
    obtain ⟨xs,u,run,good⟩ := completeAction (es:=es) e env
      (show selected c.a.q = some f by rw [sel];simp [Option.filter,keep])
      b positive lim out.1 sw out.2
    rw [searchPath,if_pos keep]
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=d) rd (Path.next (t:=k) rk (Path.next (t:=v) rv (Path.next (t:=w) rw0 run))))),good⟩
  · rw [if_neg keep] at out
    obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=es) e (by rw [sel];simp [Option.filter,keep]) out sw
    rw [searchPath,if_neg keep]
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=d) rd (Path.next (t:=k) rk (Path.next (t:=v) rv (Path.next (t:=w) rw0 run))))),good⟩

theorem completeCheck (e : Boundary c p s) (env : Environment c p s) (on : ¬off c.a.q)
    (h : EndOfParse c p s t (fields c.a.q)) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ xs u, Path c p es t (checkPath c) xs u ∧ Good c p s u := by
  cases parsed : fields c.a.q with
  | none =>
    rw [parsed,EndOfParse] at h
    rw [checkPath,parsed]
    exact completeIgnore e (by rw [selected,if_neg (show ¬(c.a.q.enabled = 0 ∨ c.a.q.capability &&& 64 = 0) from on),parsed];rfl) h safe
  | some f =>
    rw [parsed,EndOfParse] at h
    obtain ⟨ht,pos,data⟩ := h
    obtain ⟨v,rv,mv,out⟩ := checkName e (fieldsBounded e.geometry.fit parsed) ht data
    have sv : Untouched c.a (view p s) (view p v) := by rw [mv];exact safe
    rw [checkPath,parsed]
    simp only
    by_cases bad : absent f
    · rw [if_pos bad] at out ⊢
      have no : publish c.a.q f = false := by
        unfold publish
        simp only [decide_eq_false_iff_not]
        intro ok
        exact bad.elim ok.1 (fun hz => hz.elim (Nat.ne_of_gt ok.2.1) (Nat.not_lt.mpr ok.2.2.1))
      obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=es) e
        (by rw [selected,if_neg (show ¬(c.a.q.enabled = 0 ∨ c.a.q.capability &&& 64 = 0) from on),parsed];simp [Option.filter,no]) out sv
      exact ⟨_,u,.next (t:=v) rv run,good⟩
    · rw [if_neg bad] at out ⊢
      obtain ⟨xs,u,run,good⟩ := completeSearch (es:=es) e env on parsed bad out.1 out.2 sv
        (pos:=pos) (by rw [mv];exact data)
      exact ⟨_,u,.next (t:=v) rv run,good⟩

theorem complete (c : Call) (p : Mapping) (g : Geometry c.a) :
    ∃ es, ∀ {s : Machine}, Entry c p s → ∃ xs u, Execution c p s es xs u ∧ Good c p s u := by
  by_cases disabled : off c.a.q
  · refine ⟨[],?_⟩
    rintro s ⟨e,_⟩
    obtain ⟨t,rt,out⟩ := gate e
    rw [if_pos disabled] at out
    obtain ⟨xs,u,run,good⟩ := completeIgnore (es:=[]) e (by rw [selected,if_pos (show c.a.q.enabled = 0 ∨ c.a.q.capability &&& 64 = 0 from disabled)]) out.1 out.2
    refine ⟨(s,t)::xs,u,⟨?_,fun _ => rfl⟩,good⟩
    rw [route,if_pos disabled]
    exact .next (t:=t) rt run
  obtain ⟨es,go⟩ := parseRun c p 0 (c.a.q.bytes.length+1) {} g (Nat.zero_le _) (by omega)
  refine ⟨es,?_⟩
  rintro s ⟨e,env⟩
  obtain ⟨t,rt,out⟩ := gate e
  rw [if_neg disabled] at out
  obtain ⟨v,rv,sv,done⟩ := go e (env.parser disabled) out.1 out.2.1 out.2.2
  obtain ⟨xs,u,run,good⟩ := completeCheck (es:=es) e env disabled done sv
  refine ⟨(s,t)::(t,v)::xs,u,⟨?_,fun h => (disabled h).elim⟩,good⟩
  rw [route,if_neg disabled]
  exact .next (t:=t) rt (.next (t:=v) rv run)

end Libp2p.RpcPartial.RISCV64
