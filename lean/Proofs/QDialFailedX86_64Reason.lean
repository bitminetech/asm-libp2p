import Proofs.QDialFailedX86_64Search
import Models.QDialFailedX86_64Reason
import Proofs.QReasonX86_64Equal

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

section
open Libp2p.QReason.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List Event}
    (run : QReason.X86_64.Retires base trace s t) : QReason.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : QReason.X86_64.Runs base n s t) (b : QReason.X86_64.Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail

end

theorem ReasonRun.unique (x : ReasonRun c s t) (y : ReasonRun c s u) : t = u := by
  exact runs_deterministic (actual_steps x.ran) (actual_steps y.ran)

theorem invokeReason (e : Boundary rights c s) (env : ReasonEnvironment c s)
    (h : Held c s t) (site : ReasonSite c t) (prev : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, ReasonRun c t u ∧ At c s u (c.base+102) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+40) (QReason.translate c.a.q.raw) := by
  have en := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)
  have raw : (view t.mem).read64 (c.a.input+8) = c.a.q.raw := by
    have read : Unchanged (view s.mem) (view t.mem) (c.a.input+8) 8 := by
      intro x hx
      exact prev x (Args.data_of (p:=c.a.input) (n:=16) (by simp [Args.buffers]) (hx.slice (by decide)))
    rw [read.whole]
    exact (initialData e).raw
  obtain ⟨u,run,_,pc,sp,status,mem,reg,env',_⟩ := QReason.X86_64.executes c.reason t en
  unfold QReason.X86_64.referenceMemory QReason.X86_64.resultReason QReason.X86_64.inputWord at mem
  rw [site.request,site.state] at mem
  change u.mem = poke t.mem (c.frame+40) (QReason.translate (peek t.mem (c.a.input+8))) at mem
  rw [readView,raw] at mem
  have viewMem := (congrArg view mem).trans (writeView _ _ _)
  have keep : kept u = kept s := by
    apply Eq.trans _ h.keep
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env'
    simp only [kept,ScoreMeshLeave.X86_64.saved,Prod.mk.injEq]
    exact ⟨⟨reg .rbx (by simp),reg .rbp (by simp),reg .r12 (by simp),reg .r13 (by simp),
      reg .r14 (by simp),reg .r15 (by simp),env'.1,env'.2.1,by rw [env'.2.2.1],env'.2.2.2.2⟩,
      by rw [env'.2.2.2.1]⟩
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have saved : Slots c s (view u.mem) := by
    rw [viewMem]
    apply h.saved.retain
    intro j lo hi al
    exact savedWord e _ (c.frame+40) (c.frame+word j) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨j,lo,by omega,al,rfl⟩ (by
      intro eq
      have hn := congrArg BitVec.toNat (show word j = word 40 by simpa [word] using eq.symm)
      simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show 40 < 2^64 by decide)] at hn
      omega)
  have frame : Same c s u.mem := by
    rw [mem]
    exact Same.writeAt e h.frame (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  exact ⟨u,⟨en,site,run⟩,⟨⟨status,frame,keep,saved⟩,pc.trans site.link,top⟩,viewMem⟩

end Libp2p.QDialFailed.X86_64
