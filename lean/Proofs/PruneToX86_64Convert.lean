import Proofs.PruneToX86_64Memory
import Proofs.BackoffSecsX86_64Equal
namespace Libp2p.BackoffSecs.X86_64.PruneCall

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List Event}
    (run : Retires base trace s t) : Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : Runs base n s t) (b : Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail

theorem unique {base : Val} {s t u : Cpu}
    (x : Run base s t) (y : Run base s u) : t = u :=
  runs_deterministic (actual_steps x) (actual_steps y)

end Libp2p.BackoffSecs.X86_64.PruneCall

namespace Libp2p.PruneTo.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}





theorem converted (e : Boundary r b s q) : Saved s q (convert b s (seconds q) (joined s q)) :=
  packed (push (savedJoin e) (b+127)) 96 (by decide) (by decide) _

theorem roundCall (e : Boundary r b s q)
    (h : AtPC s t (b-64) (frame s) (saveLink b s (joined s q)))
    (p : t.regs.rdi = frame s+24) (a : t.regs.rsi = frame s+96) :
    ∃ u, BackoffSecs.X86_64.Run (b-64) t u ∧
      BackoffSecs.X86_64.callTrace (b-64) t = conversion b s ∧
      AtPC s u (b+127) (slot s) (convert b s (seconds q) (joined s q)) := by
  obtain ⟨ip,live,regs,sp,mem⟩ := h
  have entry := e.converter _ ip live sp p a mem
  obtain ⟨u,run,_,pc,stk,ok,out,gr,env,_⟩ := BackoffSecs.X86_64.executes _ _ entry
  have ms : BackoffSecs.X86_64.milliseconds t = q.duration := by
    rw [BackoffSecs.X86_64.milliseconds,mem,p]
    have away : ∀ x, AtByte (frame s+24) 8 x → ¬AtByte (frame s) 8 x := by
      intro x h z
      exact apart (i:=24) (j:=0) (by decide) (by decide) (by decide) h (by simpa [word] using z)
    have clear := freshWord (m:=joined s q) (b+127) away
    simp only [peek,poke,read,write] at clear
    rw [saveLink,write,clear,joined,extendBackoff,write,readStored]
  rw [mem,sp,saveLink,write,readStored] at pc
  rw [sp] at stk
  refine ⟨u,run,by rw [BackoffSecs.X86_64.callTrace,p,a,sp]; rfl,pc,ok,?_,stk,?_⟩
  · simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env
    obtain ⟨fs,gs,xmm,mx,mmx⟩ := env
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
    exact ⟨(gr .rbx (by simp)).trans k0,(gr .rbp (by simp)).trans k1,
      (gr .r12 (by simp)).trans k2,(gr .r13 (by simp)).trans k3,
      (gr .r14 (by simp)).trans k4,(gr .r15 (by simp)).trans k5,
      fs.trans k6,gs.trans k7,xmm.trans k8,mx.trans k9,mmx.trans k10⟩
  · rw [out,BackoffSecs.X86_64.referenceMemory,BackoffSecs.X86_64.resultSeconds,ms,a,mem]; rfl

end Libp2p.PruneTo.X86_64
