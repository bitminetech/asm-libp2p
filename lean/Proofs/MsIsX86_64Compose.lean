import Proofs.MsIsX86_64Body
import Proofs.MsIsX86_64Return
import Proofs.MsIsX86_64Memory
import Proofs.ByteComparisonX86_64Equal

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

abbrev Compare := ByteComparison.X86_64.Entry
abbrev ByteEntry := ByteEquality.X86_64.Entry

theorem LocalRun.prepend {base : Val} {obs tail : List Observation} {s t u : Cpu}
    (localRun : LocalRun base obs s t) (rest : Run base tail t u) : Run base (obs ++ tail) s u := by
  induction localRun with
  | done => exact rest
  | next step _ ih => exact .next (.wrapper step) (ih rest)

theorem prependCompare {base stop : Val} {obs tail : List Observation} {s t u : Cpu}
    (call : ByteComparison.X86_64.FirstReturn (callee base) stop obs s t)
    (rest : Run base tail t u) : Run base (obs ++ tail) s u := by
  induction call with
  | done => exact rest
  | next _ step _ ih => exact .next (.compare step) (ih rest)

theorem snapshotAgree {m n : Mem} {r : Region} (h : Agree m n r.base r.size) :
    ByteEquality.X86_64.snapshot m r = ByteEquality.X86_64.snapshot n r := by
  unfold ByteEquality.X86_64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i hm hn
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have fit : i < r.size := by simpa using hm
    change UInt8.ofBitVec (m.read (r.base + BitVec.ofNat 64 i)) = _
    rw [h _ ⟨i, fit, rfl⟩]
    rfl

theorem outOnLarge {s : Cpu} (large : ¬ (count s).toNat ≤ maximumComparedBytes) :
    result s = 0 := by
  unfold result isMatch
  rw [dif_neg (fun h => large h.2.2.2.2.1)]
  rfl

private theorem codeRegion0 (base : Val) :
    (⟨base, image.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]

theorem clearPreservesCode {base : Val} {s : Cpu} (e : Entry base s) :
    HasImage base (clearResult s) := by
  have distinct := resultDisjoint e (List.mem_append_right _ (codeRegion0 base))
    (e.validCode _ (codeRegion0 base))
  have same : Agree s.mem s.mem base image.length := fun _ _ => rfl
  exact image_agree (same.writeWord distinct) e.wrapper

theorem clearPreservesReturn {base : Val} {s : Cpu} (e : Entry base s) :
    (clearResult s).readSize .q s.regs.rsp = returnAddress s := by
  apply readWord_disjoint
  intro a saved written
  have address : s.regs.rsp = (frame s).base + BitVec.ofNat 64 80 := by
    rw [frameOffset s 80 (by decide)]
    simp
  exact e.framePrivate (resultRegion s) (by simp) a
    (span_contains (frame_valid e) (frameWord 80 (by decide) address saved))
    (span_contains e.resultValid written)

theorem largeInvocation {base : Val} {s : Cpu} (e : Entry base s)
    (large : ¬ (count s).toNat ≤ maximumComparedBytes) :
    ∃ t, Run base (trace base s) s t ∧ t.mem = clearResult s ∧
      t.regs.rax = 0 ∧ t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 := by
  obtain ⟨u, path, registers, memory, pc, live⟩ := prefixRun e
  have ut : u.rip = resume base := by simpa [lengthPath, large, resume] using pc
  obtain ⟨t, finish, returned, mem, normal, stack, status⟩ := finishRun e
    (memory.symm ▸ clearPreservesCode e) (congrArg Regs.rsp registers) ut
    (memory.symm ▸ clearPreservesReturn e) live
  refine ⟨t, ?_, mem.trans memory, status, returned, normal, stack⟩
  have run := path.prepend (finish.prepend (.done t))
  simpa only [trace, if_neg large, List.append_nil] using run

end Libp2p.MsIs.X86_64
