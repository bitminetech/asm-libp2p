import Proofs.PruneToARM64Memory
import Proofs.BackoffSecsARM64Equal
namespace Libp2p.BackoffSecs.ARM64.PruneCall
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ out, Run base s out ∧ out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  have separated (i : Fin 15) (j : Fin 4) (k : Fin 8) :
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
      (Ne.symm (entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩))
  obtain ⟨out, run, mem, zero, pc, sp, status, frame, regs⟩ :=
    executes base s entry.pc entry.loaded entry.running entry.inputReadable entry.outputWritable separated
  have word : roundedWord (milliseconds s) = result s := by
    apply BitVec.eq_of_toNat_eq
    rw [roundedWord_reference, result, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (result_fits _ (milliseconds s).isLt)]
  exact ⟨out, run, by simpa only [referenceMemory, ← word, milliseconds] using mem,
    zero, pc, sp, status, frame, regs⟩

private theorem actual_steps {p : Program} {s t : State} {trace : List Access}
    (run : Retires p trace s t) : StepsN p trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec running fetched _ _ => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  induction a generalizing right with
  | refl => cases b; rfl
  | step one _ ih =>
    cases b with
    | step other tail =>
      apply ih
      have oneStep {a l r : State} (x : Step (program base) a l) (y : Step (program base) a r) : l = r := by
        cases x <;> cases y <;> simp_all [noHooks]
      exact (oneStep one other).symm ▸ tail

theorem unique {base : BitVec 64} {s t u : State}
    (x : Run base s t) (y : Run base s u) : t = u :=
  deterministic base (actual_steps x) (actual_steps y)

end Libp2p.BackoffSecs.ARM64.PruneCall

namespace Libp2p.PruneTo.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


theorem converted (e : CallBoundary b s q) : Saved s q (convert s (seconds q) (joined s q)) :=
  packed (savedJoin e) 96 (by decide) (by decide) _

theorem roundCall (e : CallBoundary b s q) (h : AtPC s t (b-64) (joined s q))
    (lk : t.readReg64 .lr = b+120) (p : ptr t = frame s+24) (a : arg t = frame s+96) :
    ∃ u, BackoffSecs.ARM64.Run (b-64) t u ∧
      BackoffSecs.ARM64.callTrace (b-64) t = conversion b s ∧
      AtPC s u (b+120) (convert s (seconds q) (joined s q)) := by
  obtain ⟨ip,live,sp,ctx,regs,fp,mem⟩ := h
  have entry := e.converter _ ip live sp lk fp p a mem ctx
  obtain ⟨u,run,out,_,pc,stk,status,env,gr⟩ := BackoffSecs.ARM64.PruneCall.execution _ _ entry
  change t.readReg64 .x0 = _ at p
  change t.readReg64 .x1 = _ at a
  have ms : BackoffSecs.ARM64.milliseconds t = q.duration := by
    rw [BackoffSecs.ARM64.milliseconds,mem,p,joined,extendBackoff]
    exact readWordWrite _ _ _
  refine ⟨u,run,by rw [BackoffSecs.ARM64.callTrace,p,a]; rfl,
    pc.trans lk,status.trans live,stk.trans sp,env.trans ctx,?_,(gr 29 (by decide)).trans fp,?_⟩
  · intro i hi x y z
    exact (gr i (by simp;bv_omega)).trans (regs i hi x y z)
  · rw [out,BackoffSecs.ARM64.referenceMemory,BackoffSecs.ARM64.result,ms,a,mem]; rfl

end Libp2p.PruneTo.ARM64
