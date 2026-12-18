import Proofs.QOpenedX86_64CallBind
import Proofs.QOpenedX86_64CallReject
import Proofs.QOpenedX86_64CallCancel
import Proofs.QOpenedX86_64Finish
import Proofs.QOpenedX86_64PathCancelled
import Proofs.QOpenedX86_64PathRejected
import Proofs.QOpenedX86_64PathUnwanted
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Later
namespace Libp2p.QOpened.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q

def Completes (r : Rights) (b : Word) (s : Cpu) (q : Request) (t : Cpu) (ks : List Block) :=
  ∃ v, Chain r b s q t v ks ∧ Done b s v q

theorem prepend {k : Block} {ks : List Block} (p : Piece r b s q t u k)
    (h : Completes r b s q u ks) : Completes r b s q t (k::ks) := by
  obtain ⟨v,path,ok⟩ := h
  exact ⟨v,⟨u,p,path⟩,ok⟩

theorem code {ks : List Block} {xs : List (Fin 88)} (p : Part r b s q xs t u)
    (h : Completes r b s q u ks) : Completes r b s q t (.code xs::ks) :=
  prepend (k:=.code xs) p h

theorem done (e : Boundary r b s q) (d : Live s t (b+378)) (mem : t.mem = result b s q)
    (st : Stable (Rest s q) (spilled s) t.mem) : Completes r b s q t finishRoute := by
  obtain ⟨v,part,abi,ok,hm,foot⟩ := finish e d rfl st
  exact ⟨v,⟨v,part,rfl⟩,abi,ok,hm.trans mem,foot⟩

theorem doBind (e : Boundary r b s q) (ok : binds q) (d : Live s t (b+363))
    (mem : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) :
    Completes r b s q t bindRoute := by
  obtain ⟨u,w,p,call,l,m,h⟩ := callBind e ok d mem st
  apply code p
  apply prepend call
  apply done e l _ h
  rw [m]
  rcases ok with a|⟨a,g⟩
  · simp only [result,reference,pending,a,reduceCtorEq,↓reduceIte]
  · simp only [result,reference,pending,a,↓reduceIte,if_neg g]

theorem doCancel (e : Boundary r b s q) (tag : q.tag ≠ 0) (ok : decision q = .abort)
    (d : Live s t (b+195)) (m : t.mem = looked b s q) (x : arg t = ptr s) :
    Completes r b s q t [.code cancelPath,.cancel,.code cancelledPath,.code finishPath] := by
  obtain ⟨u,w,p,call,l,mw,h⟩ := callCancel e ok d m x
  obtain ⟨v,path,g,mv⟩ := stepCancelled e l rfl h
  apply code p
  apply prepend call
  apply code path
  apply done e g _ (mv.symm ▸ h)
  rw [mv,mw]
  simp only [result,reference,initial,ok,if_neg tag]

theorem doReject (e : Boundary r b s q) (ok : rejects q) (d : Live s t (b+336))
    (mem : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q))
    (later : Stable (Later s) (saved s q) (pending b s q)) :
    Completes r b s q t rejectRoute := by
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

theorem doUnwanted (e : Boundary r b s q) (why : decision q = unwanted q ∨ (decision q = .create ∧ allocated q = 0))
    (d : Live s t (b+326)) (mem : t.mem = pending b s q)
    (st : Stable (Rest s q) (spilled s) (pending b s q))
    (later : Stable (Later s) (saved s q) (pending b s q)) :
    Completes r b s q t (unwantedRoute q) := by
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

end Libp2p.QOpened.X86_64
