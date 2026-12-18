import Proofs.QOpenedARM64CallBind
import Proofs.QOpenedARM64CallReject
import Proofs.QOpenedARM64CallCancel
import Proofs.QOpenedARM64Finish
import Proofs.QOpenedARM64PathCancelled
import Proofs.QOpenedARM64PathRejected
import Proofs.QOpenedARM64PathUnwanted
import Proofs.QOpenedARM64Later
namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ arg t = 0 ∧ t.mem = result b s q ∧ Footprint s t q

def Completes (b : Word) (s : State) (q : Request) (t : State) (ks : List Block) :=
  ∃ v, Chain b s q t v ks ∧ Done b s v q

theorem prepend {k : Block} {ks : List Block} (p : Piece b s q t u k)
    (h : Completes b s q u ks) : Completes b s q t (k::ks) := by
  obtain ⟨v,path,ok⟩ := h
  exact ⟨v,⟨u,p,path⟩,ok⟩

theorem code {ks : List Block} {xs : List (Fin 80)} (p : Part b s q xs t u)
    (h : Completes b s q u ks) : Completes b s q t (.code xs::ks) :=
  prepend (k:=.code xs) p h

theorem done (e : CallBoundary b s q) (d : Live s t (b+308)) (mem : t.mem = result b s q)
    (st : Stable (Rest s q) (spilled s) t.mem) : Completes b s q t finishRoute := by
  obtain ⟨v,part,abi,ok,hm,foot⟩ := finish e d rfl st
  exact ⟨v,⟨v,part,rfl⟩,abi,ok,hm.trans mem,foot⟩

theorem doBind (e : CallBoundary b s q) (ok : binds q) (d : Live s t (b+296))
    (mem : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) :
    Completes b s q t bindRoute := by
  obtain ⟨u,w,p,call,l,m,h⟩ := callBind e ok d mem st
  apply code p
  apply prepend call
  apply done e l _ h
  rw [m]
  rcases ok with a|⟨a,g⟩
  · simp only [result,reference,pending,a,reduceCtorEq,↓reduceIte]
  · simp only [result,reference,pending,a,↓reduceIte,if_neg g]

theorem doCancel (e : CallBoundary b s q) (tag : q.tag ≠ 0) (ok : decision q = .abort)
    (d : Live s t (b+152)) (m : t.mem = looked b s q) (x : arg t = ptr s) :
    Completes b s q t [.code cancelPath,.cancel,.code cancelledPath,.code finishPath] := by
  obtain ⟨u,w,p,call,l,mw,h⟩ := callCancel e ok d m x
  obtain ⟨v,path,g,mv⟩ := stepCancelled e l rfl h
  apply code p
  apply prepend call
  apply code path
  apply done e g _ (mv.symm ▸ h)
  rw [mv,mw]
  simp only [result,reference,initial,ok,if_neg tag]

theorem doReject (e : CallBoundary b s q) (ok : rejects q) (d : Live s t (b+272))
    (mem : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q))
    (later : Stable (Later s) (saved s q) (pending b s q)) :
    Completes b s q t rejectRoute := by
  have lo := e.valid.events.2.1
  have hi := e.valid.events.2.2
  have ev := (earlyRead e (laterEarly later) 1504 (by omega)).trans e.fields.events
  obtain ⟨u,w,p,call,l,m,h⟩ := callReject e ok d mem st ev
  obtain ⟨v,path,g,mv⟩ := stepRejected e l rfl h
  apply code p
  apply prepend call
  apply code path
  apply done e g _ (mv.symm ▸ h)
  rw [mv,m]
  rcases ok with a|⟨a,f⟩
  · simp only [result,reference,pending,a,reduceCtorEq,↓reduceIte]
  · simp only [result,reference,pending,a,↓reduceIte,if_pos f]

theorem doUnwanted (e : CallBoundary b s q) (why : decision q = unwanted q ∨ (decision q = .create ∧ allocated q = 0))
    (d : Live s t (b+264)) (mem : t.mem = pending b s q)
    (st : Stable (Rest s q) (spilled s) (pending b s q))
    (later : Stable (Later s) (saved s q) (pending b s q)) :
    Completes b s q t (unwantedRoute q) := by
  obtain ⟨v,p,l,m,_⟩ := stepUnwanted e d mem st (laterWire e later)
  unfold unwantedRoute
  apply code p
  by_cases zero : q.wire = 0
  · rw [if_pos zero] at l ⊢
    apply done e l _ (m.symm ▸ st)
    rcases why with h|h
    · simp [unwanted,zero] at h
      rw [m]
      simp [result,reference,pending,h]
    · exact False.elim (wireNeeded q (.inr (.inr h)) zero)
  · rw [if_neg zero] at l ⊢
    apply doReject e _ l m st later
    simpa only [rejects,unwanted,if_neg zero] using why

end Libp2p.QOpened.ARM64
