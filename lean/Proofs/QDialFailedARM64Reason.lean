import Proofs.QDialFailedARM64Search
import Models.QDialFailedARM64Reason
import Proofs.QReasonARM64Equal

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

section
open Libp2p.QReason.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem translateExecution (base : BitVec 64) (s : State) (entry : QReason.ARM64.Entry base s) :
    ∃ out, QReason.ARM64.Run base s out ∧ out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  have separated (i : Fin 14) (j : Fin 4) (k : Fin 8) :
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
      (Ne.symm (entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩))
  obtain ⟨out, run, mem, zero, pc, sp, status, frame, regs⟩ :=
    QReason.ARM64.executes base s entry.pc entry.loaded entry.running entry.inputReadable entry.outputWritable separated
  exact ⟨out, run, mem, zero, pc, sp, status, frame, regs⟩

private theorem actual_steps {p : Program} {s t : State} {trace : List QReason.ARM64.Access}
    (run : QReason.ARM64.Retires p trace s t) : StepsN p trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec running fetched _ _ => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (QReason.ARM64.program base) n s left) (b : StepsN (QReason.ARM64.program base) n s right) : left = right := by
  have noHooks (pc : BitVec 64) : (QReason.ARM64.program base).externAt? pc = none := rfl
  induction a generalizing right with
  | refl => cases b; rfl
  | step one _ ih =>
    cases b with
    | step other tail =>
      apply ih
      have oneStep {a l r : State} (x : Step (QReason.ARM64.program base) a l) (y : Step (QReason.ARM64.program base) a r) : l = r := by
        cases x <;> cases y <;> simp_all [noHooks]
      exact (oneStep one other).symm ▸ tail

end

theorem ReasonRun.unique (x : ReasonRun c s t) (y : ReasonRun c s u) : t = u := by
  exact deterministic c.reason (actual_steps x.ran) (actual_steps y.ran)

theorem invokeReason (e : Boundary c s) (env : ReasonEnvironment c s)
    (h : Held c s t) (site : ReasonSite c t) (prev : Untouched c.a s.mem t.mem) :
    ∃ u, ReasonRun c t u ∧ At c s u (c.base+100) ∧
      u.mem = t.mem.write64 (c.frame+40) (QReason.translate c.a.q.raw) := by
  have en := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)
  have raw : t.mem.read64 (c.a.input+8) = c.a.q.raw := by
    have read : Unchanged s.mem t.mem (c.a.input+8) 8 := by
      intro x hx
      exact prev x (Args.data_of (p:=c.a.input) (n:=16) (by simp [Args.buffers]) (hx.slice (by decide)))
    rw [read.whole]
    exact (initialData e).raw
  obtain ⟨u,run,mem,_,pc,sp,status,same,reg⟩ := translateExecution c.reason t en
  unfold QReason.ARM64.referenceMemory QReason.ARM64.result QReason.ARM64.inputWord at mem
  rw [site.request,site.state,raw] at mem
  have viewMem := mem
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j ((by decide : ∀ k : BitVec 5, 18 ≤ k.toNat → k ∉ [0#5,2#5,3#5,4#5]) j lo)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  have saved : Slots c s u.mem := by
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
  exact ⟨u,⟨en,site,run⟩,⟨⟨status.trans h.live,frame,keep,saved⟩,pc.trans site.link,sp.trans site.stack⟩,viewMem⟩

end Libp2p.QDialFailed.ARM64
