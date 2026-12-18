import Proofs.OnPartialSendARM64Result
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


def writes (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.key.extent x ∨ buffers s x ∨ nested s x

theorem childRange (e : CallBoundary b s q) {f : Bool}
    (site : AtCall s u (b+27184) (b+232) (ptr s) (arg s+offset f) (passed s q)) :
    ∀ x, GSSendPartial.ARM64.footprint u (packet q f) x → writes s q x := by
  rintro x ((h|h|h)|h)
  · exact .inr (.inr (.inl (by unfold GSSendPartial.ARM64.localBytes GSSendPartial.ARM64.frame at h; rw [site.sp] at h;exact h)))
  · change Contains (ptr u) q.heap.extent x at h
    rw [site.state,e.valid.state] at h
    exact .inl h
  · change Contains (arg u) 152 x at h
    rw [site.input] at h
    exact .inr (.inl (inBuffers s f h))
  · unfold GSSendPartial.ARM64.innerBytes GSSendPartial.ARM64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inr h))

theorem savedWord (e : CallBoundary b s q)
    (safe : Stable (writes s q) (passed s q) m) (j : Nat) (hj : j+8 ≤ 80) :
    m.read64 (frame s+word j) = (ready s q).read64 (frame s+word j) := by
  refine Eq.trans ?_ (keptSlot e j hj)
  apply safe.read64
  intro k hk hit
  have atFrame := frameWord s j hj (a:=frame s+word j+word k) ⟨⟨k,hk⟩,rfl⟩
  rcases hit with h|h|h
  · exact e.stackApart _ atFrame h
  · exact (e.outer _ atFrame).2 h
  · exact (e.outer _ atFrame).1 h

theorem launchRun (e : CallBoundary b s q) (d : Live s t (b+212))
    (mem : t.mem = ready s q) {f : Bool} (sel : selection q = some f)
    (input : arg t = arg s+offset f) :
    ∃ v, Chain b s q t v (launch f) ∧ Done b s v q := by
  have src : arg t = descriptor (arg s) q := by rw [descriptor,descriptor_selected sel,input]
  obtain ⟨u,part,held,site,ev⟩ := sendCall e d mem src sel
  have entry := e.sendEntry f sel u site ev
  obtain ⟨v,run,abi,_,res,foot⟩ := GSSendPartial.ARM64.handlerRun entry
  have fx : Stable (writes s q) (passed s q) v.mem := by
    rw [← site.mem]
    exact widen foot (childRange e site)
  have total := thenWrite (passedSafe s q)
    (widen fx (fun x h => h.elim (fun z => .inl (.inr z)) (fun z => .inr z)))
  have matchesResult : Matches b s q v := by
    rw [Matches,reference,sel]
    exact ⟨u,site,ev,res,GSSendPartial.outcome (e.valid.packet f sel)⟩
  have live : Live s v (b+232) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.1,
      env.trans held.2.1,fun j hj a b c => (keep j hj).trans (held.2.2 j hj a b c)⟩
  have st := restStack (readySafe s q) q
  have z := savedWord e fx 0 (by decide)
  simp [word] at z
  have l := savedWord e fx 8 (by decide)
  obtain ⟨w,exit,done⟩ := close e live total matchesResult (z.trans (keep0 e st)) (l.trans (keep8 e st))
  exact ⟨w,⟨u,part,v,⟨sel,site,ev,entry,run⟩,exit⟩,done⟩

end Libp2p.OnPartialSend.ARM64
