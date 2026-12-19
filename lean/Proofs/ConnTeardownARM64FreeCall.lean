import Proofs.ConnTeardownARM64Invoke1
import Proofs.HeapFreeARM64Equal
import Models.ConnTeardownARM64Free
import Proofs.ConnTeardownTrail
import Proofs.ConnTeardownARM64Release

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}


theorem freeReadable (q : HeapFree.Request) (s : State) (a : Word) (k : Nat)
    (start : s.mem.canRead a k = true) : (HeapFree.ARM64.result s q).canRead a k = true := by
  have applyAll (m : Memory) (xs : List HeapFree.Edit) (h : m.canRead a k = true) :
      (HeapFree.applyEdits Memory.write64 (HeapFree.ARM64.ptr s) m xs).canRead a k = true := by
    induction xs generalizing m with
    | nil => exact h
    | cons x xs ih => exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ h)
  exact applyAll _ _ start

theorem invokeFree (e : Boundary c s) (env : FreeEnvironment c s before)
    (h : Held c s t) (site : ReleaseSite c t) (prev : before (project c.a t.mem))
    (data : HeapFree.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.q.rx) :
    ∃ u, FreeRun c t u ∧ At c s u (c.base+820) ∧
      freeState c c.a.q.rx before (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev e.geometry.rx data
  have term : HeapFree.ARM64.TerminationClaim := HeapFree.ARM64.equal.termination
  obtain ⟨u,run,abi,_,post,foot,_⟩ := HeapFree.ARM64.verified entry
  obtain ⟨_,_,bnd,_⟩ := term c.release t c.a.q.rx entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (freeReadable c.a.q.rx t) x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write _ _ ok
  have reg := abi.2.2
  have same := abi.2.1
  have status : u.status = t.status := by exact (congrArg State.status same : (ambient u).status = (ambient t).status)
  have sp : u.sp = t.sp := by exact (congrArg State.sp same : (ambient u).sp = (ambient t).sp)
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have pc := abi.1
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,prev,site,data,?_⟩
  rw [post]

theorem clearConnection (e : Boundary c s) (env : FreeEnvironment c s before)
    (h : At c s t (c.base+792)) (prev : before (project c.a t.mem)) :
    ∃ u tr, ClearRun c t u tr ∧ At c s u (c.base+852) ∧
      clear (writeState c.a) c.a.connection (freeState c c.a.q.rx before) (project c.a u.mem) := by
  obtain ⟨a,ra,ha,ma,a0,a5⟩ := releaseAddress e h (env.fields _ prev).1
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e ha a0 a5
  obtain ⟨d,rd,hd,site,same,apart⟩ := toRelease e hb b0 b1
  have tr := Tracked.move (remember e (Tracked.start c.a c.frame a.mem) 64 (c.a.q.rx.offset) (by decide) (by decide) (by decide)) mb
  have intact := carry (carry (show before (project c.a a.mem) by rw [ma];exact prev) tr.1) same
  have pointer := (shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans (tr.read 64 _ rfl)
  obtain ⟨f,rf,hf,post⟩ := invokeFree e env hd site intact ⟨pointer,(env.fields _ intact).2⟩
  obtain ⟨g,rg,hg,mg,g4,g5⟩ := restoreAddress e hf
  obtain ⟨u,ru,hu,mu⟩ := clearParser e hg g4 g5
  refine ⟨u,(d,f),⟨(ra.append rb).append rd,rf,rg.append ru⟩,hu,?_⟩
  rw [mu,mg]
  exact ⟨_,⟨_,⟨_,⟨_,post,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end Libp2p.ConnTeardown.ARM64
