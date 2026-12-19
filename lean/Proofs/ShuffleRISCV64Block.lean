import Proofs.RandomBelowRISCV64Equal
import Proofs.ShuffleRISCV64Writes

noncomputable section
namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false in
theorem verifiedForShuffle (e : Entry b d s m) :
    ∃ u a v c t n, Run b d s m u a v c t n ∧ Safe b d s u a v c ∧ Ready b d s u ∧
      Correct b d s t ∧ ABI s t m n ∧ Frame (buffers b d s) s.mem.read8 t.mem.read8 ∧
      (∀ p, ¬(buffers b d s).state.Contains p → ¬(buffers b d s).owned.Contains p →
        ¬(buffers b d s).counter.Contains p → t.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → t.mem.canWrite p n = true) := by
  obtain ⟨u,a,pre,r,keep,slot⟩ := reach e
  have start := pre.view e.view
  have ab := e.board.of_system pre.system
  have h := prepare (r.grants e) r.prepared
  obtain ⟨c,v,symbolic,perms,ran,output⟩ :=
    invoke (r.grants e) r.prepared a (r.placement e) ab start
  unfold Input at h ran
  rw [r.dst] at output
  have entry : SailEntry (sha b d) u a (msg s) 64 := ⟨h,r.placement e,ab,start⟩
  have placed := entry.placement.access_trace entry.caller
  rw [msg_size] at placed
  have safe : Safe b d s u a v c := ⟨entry,ran,perms,placed,covered b d s⟩
  obtain ⟨actual,agrees,system,res,frame⟩ := ran
  obtain ⟨whole,advanced,code,link,allowed⟩ := frameLink e u v r frame slot
  have status : v.reg 10 = 0 := by
    have eq := res.status
    unfold material at eq
    rw [(conformance _).1] at eq
    exact eq
  have kept : preserved s v := by
    refine ⟨res.restored.trans keep.1,?_⟩
    intro reg hreg
    exact (res.untouched _ (List.mem_cons_of_mem _ hreg)).trans (keep.2 _ hreg)
  obtain ⟨t,n,post,mem,sp,pc,ra,x0,nv⟩ := epilogue e (ab.of_system system) agrees
    code (res.pc.trans r.link) (res.sp.trans r.sp) kept link allowed
  refine ⟨u,a,v,c,t,n,⟨pre,symbolic,actual,post⟩,safe,r,⟨x0.trans status,?_⟩,
    ⟨nv,sp,pc,ra,(pre.system.trans system).trans post.system,post.view agrees⟩,?_,?_,?_,?_⟩
  · rw [mem]; exact ⟨output,advanced⟩
  · rw [mem]; exact whole
  · rw [mem]
    intro p dst outside count
    refine Eq.trans ?_ (r.stable.frame _ outside count)
    apply frame
    · unfold callerStack entryStack
      rw [r.sp]
      exact fun h => outside (e.valid.inChild _ h)
    · unfold callerOutput
      rw [r.dst]; exact dst
  · rw [mem]
    intro p bytes h
    exact RandomBelow.RISCV64.afterRun _ u v _ symbolic p bytes (r.stable.read _ _ h)

  · rw [mem]
    intro p bytes h
    exact Shuffle.RISCV64.afterRun _ u v _ symbolic p bytes (by rw [r.stable.write];exact h)

end Libp2p.RandomBlock.RISCV64
