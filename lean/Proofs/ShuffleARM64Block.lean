import Proofs.RandomBelowARM64Equal
import Proofs.ShuffleARM64Writes

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



set_option linter.unusedSimpArgs false in
theorem verifiedForShuffle (e : Entry b d s) :
    ∃ u v t, Run b d s u v t ∧ Safe b d s u v ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 ∧
      (∀ p, ¬(buffers b d s).state.Contains p → ¬(buffers b d s).owned.Contains p →
        ¬(buffers b d s).counter.Contains p → t.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → t.mem.canWrite p n = true) := by
  obtain ⟨u,pre,r,keptU,slots⟩ := reach e
  have entry := prepare (r.grants e) r.prepared
  obtain ⟨v,ran,ok⟩ := invoke (r.grants e) r.prepared
  unfold Input at entry
  rw [r.dst] at ok
  have caller : CallerEntry (sha b d) u (msg s) 64 := entry
  obtain ⟨whole,advanced,code,pair,r0,r1⟩ := frameLink e u v r ran slots
  have safe : Safe b d s u v := by
    refine ⟨caller,ran,?_,covered b d s⟩
    intro obs h
    apply strict caller
    rw [msg_size]; exact h
  obtain ⟨exec,_,stable,nv,stack,pc,status,live,fr,_,traceOK⟩ := ran
  have keptV : kept s v :=
    ⟨stable.trans keptU.1,fun i => (congrFun nv _).trans (keptU.2 i)⟩
  obtain ⟨z,post,mem,sp,ip,run,x0,nvs,platform⟩ := epilogue e code live (pc.trans r.link)
    (stack.trans r.sp) keptV pair r0 r1
  refine ⟨u,v,z,⟨pre,exec,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nvs,platform,sp,ip,run⟩,?_,?_,?_,?_⟩
  · rw [mem]; exact ⟨ok,advanced⟩
  · rw [mem]; exact whole
  · rw [mem]
    intro p dst outside count
    refine Eq.trans ?_ (r.stable.frame _ outside count)
    apply fr
    · unfold entryStack
      rw [r.sp]
      exact caller_outside_delta _ e.valid.below _ (fun h => outside (e.valid.inChild _ h))
    · rw [r.dst]
      exact caller_outside_delta _ e.valid.dst _ dst
  · rw [mem]
    intro p bytes h
    obtain ⟨obs,trace⟩ := traceOK
    have words := runWordsObserved_erases (wholeCallCode 40) u
    rw [trace] at words
    exact RandomBelow.ARM64.afterWords _ u v (whole_call_permitted _) words.symm p bytes
      (r.stable.read _ _ h)

  · rw [mem]
    intro p bytes h
    obtain ⟨obs,trace⟩ := traceOK
    have words := runWordsObserved_erases (wholeCallCode 40) u
    rw [trace] at words
    exact Shuffle.ARM64.afterWords _ u v (whole_call_permitted _) words.symm p bytes
      (by rw [r.stable.write];exact h)

end Libp2p.RandomBlock.ARM64
