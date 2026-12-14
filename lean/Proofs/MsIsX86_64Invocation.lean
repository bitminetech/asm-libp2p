import Proofs.MsIsX86_64Entry
import Proofs.MsIsX86_64Reference

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem outputApartReturn {base : Val} {s : Cpu} (e : Entry base s) :
    Disjoint s.regs.rsp 8 s.regs.rcx 8 := by
  intro a saved written
  have at80 : s.regs.rsp = (frame s).base + BitVec.ofNat 64 80 := by
    rw [frameOffset s 80 (by decide)]
    simp
  exact e.framePrivate (resultRegion s) (by simp) a
    (span_contains (frame_valid e) (frameWord 80 (by decide) at80 saved))
    (span_contains e.resultValid written)

private theorem comparedMemory {base : Val} {s : Cpu} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) (called : Bool) :
    let v := calleeInput base s
    let m := ByteComparison.X86_64.resultMemory (callee base) v
      (ByteComparison.X86_64.outcome v) called
    HasImage base m ∧ m.readSize .q s.regs.rsp = returnAddress s ∧
      m.readSize .q s.regs.rcx = result s := by
  let v := calleeInput base s
  let temp := if called then ByteComparison.X86_64.savedMemory (callee base) v else v.mem
  have slot : ByteComparison.X86_64.callSlot v = (frame s).base := compareStack s
  have codeList : (⟨base, image.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]
  have codeFit := e.validCode _ codeList
  have agree : Agree temp s.mem base image.length := by
    have init := memoryCallAgree e codeFit (List.mem_append_right _ codeList)
    cases called
    · exact init
    · change Agree ((callMemory base s).writeSize .q (ByteComparison.X86_64.callSlot v)
        (ByteComparison.X86_64.sitePC (callee base) 21)) s.mem base image.length
      rw [slot]
      have apart := frameWrite e codeFit (List.mem_append_right _ codeList) 0 (by decide)
      rw [BitVec.add_zero] at apart
      exact init.writeWord apart
  have ret : temp.readSize .q s.regs.rsp = returnAddress s := by
    cases called
    · exact callKeepsReturn e
    · change ((callMemory base s).writeSize .q (ByteComparison.X86_64.callSlot v)
        (ByteComparison.X86_64.sitePC (callee base) 21)).readSize .q s.regs.rsp = _
      rw [slot]
      have apart := slotVsReturn s 0 (by decide)
      rw [BitVec.add_zero] at apart
      rw [readWord_disjoint _ _ _ _ apart]
      exact callKeepsReturn e
  have initResult : (callMemory base s).readSize .q s.regs.rcx = 0 := by
    have apart (i : Nat) (fit : i + 8 ≤ 80) :
        Disjoint s.regs.rcx 8 ((frame s).base + BitVec.ofNat 64 i) 8 :=
      frameWrite e e.resultValid (by simp) i (by omega)
    have atJob : job s = (frame s).base + 24#64 := (frameOffset s 24 (by decide)).symm
    have atCall : callStack s = (frame s).base + 16#64 := (frameOffset s 16 (by decide)).symm
    dsimp only [callMemory, jobMemory, clearResult]
    rw [jobAddress s 8, jobAddress s 16, jobAddress s 24, jobAddress s 32, jobAddress s 40, atJob, atCall]
    rw [readWord_disjoint _ _ _ _ (apart 16 (by decide)),
      readWord_disjoint _ _ _ _ (apart 64 (by decide)),
      readWord_disjoint _ _ _ _ (apart 56 (by decide)),
      readWord_disjoint _ _ _ _ (apart 48 (by decide)),
      readWord_disjoint _ _ _ _ (apart 40 (by decide)),
      readWord_disjoint _ _ _ _ (apart 32 (by decide)),
      readWord_disjoint _ _ _ _ (apart 24 (by decide))]
    exact readSize_writeSize_q _ _ _
  have zeroResult : temp.readSize .q s.regs.rcx = 0 := by
    cases called
    · exact initResult
    · change ((callMemory base s).writeSize .q (ByteComparison.X86_64.callSlot v)
        (ByteComparison.X86_64.sitePC (callee base) 21)).readSize .q s.regs.rcx = _
      rw [slot]
      have apart := frameWrite e e.resultValid (by simp) 0 (by decide)
      rw [BitVec.add_zero] at apart
      change Disjoint s.regs.rcx 8 (frame s).base 8 at apart
      rw [readWord_disjoint _ _ _ _ apart]
      exact initResult
  have out := callOutcome e small
  change HasImage base (ByteComparison.X86_64.resultAt temp s.regs.rcx
    (ByteComparison.X86_64.outcome v)) ∧ _
  cases outcome : ByteComparison.X86_64.outcome v with
  | none =>
    change HasImage base temp ∧ temp.readSize .q s.regs.rsp = returnAddress s ∧
      temp.readSize .q s.regs.rcx = result s
    change ByteEquality.X86_64.resultValue ((ByteComparison.X86_64.outcome v).getD false) = result s at out
    rw [outcome] at out
    exact ⟨image_agree agree e.wrapper, ret, zeroResult.trans out⟩
  | some b =>
    change HasImage base (temp.writeSize .q s.regs.rcx (ByteEquality.X86_64.resultValue b)) ∧ _
    have apart := resultDisjoint e (List.mem_append_right _ codeList) codeFit
    change ByteEquality.X86_64.resultValue ((ByteComparison.X86_64.outcome v).getD false) = result s at out
    rw [outcome] at out
    refine ⟨image_agree (agree.writeWord apart) e.wrapper, ?_, ?_⟩
    · change (temp.writeSize .q s.regs.rcx (ByteEquality.X86_64.resultValue b)).readSize .q
        s.regs.rsp = returnAddress s
      rw [readWord_disjoint _ _ _ _ (outputApartReturn e)]
      exact ret
    · change (temp.writeSize .q s.regs.rcx (ByteEquality.X86_64.resultValue b)).readSize .q
        s.regs.rcx = result s
      rw [readSize_writeSize_q]
      exact out

def smallMemory (base : Val) (s : Cpu) : Mem :=
  let v := calleeInput base s
  ByteComparison.X86_64.resultMemory (callee base) v
    (ByteComparison.X86_64.outcome v) (ByteComparison.X86_64.callsLeaf v)

theorem smallInvocation {base : Val} {s : Cpu} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    ∃ t, Run base (trace base s) s t ∧ t.mem.readSize .q s.regs.rcx = result s ∧
      t.regs.rax = 0 ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = smallMemory base s := by
  let c := callee base
  let v := calleeInput base s
  obtain ⟨u, front, regs, mem, pc, live⟩ := prefixRun e
  have bodyPC : u.rip = base + 23 := by
    simpa [lengthPath, small] using pc
  obtain ⟨q, body, qp, qm, ql, qr⟩ := bodyRun e regs mem bodyPC live
  have same : ByteComparison.X86_64.LeafGeometry q v := {
    memory := qm
    jobBase := by rw [qr]
    leftBase := by rw [qr]
    rightBase := by rw [qr]
    resultBase := by rw [qr]
    stack := by rw [qr] }
  have exemplar : Compare c v := compareEntry e small
  have actual : Compare c q :=
    compareEntryFromGeometry same exemplar (qp.trans (BitVec.add_zero _).symm) ql
  have sameRight : ByteComparison.X86_64.rightLength q = ByteComparison.X86_64.rightLength v := by
    simp only [ByteComparison.X86_64.rightLength, same.memory, same.jobBase]
  have comparatorLog := ByteComparison.X86_64.trace_public actual exemplar
    ⟨same.job, sameRight, same.jobBase, same.leftBase, same.rightBase, same.resultBase, same.stack⟩
  have modelRet : ByteComparison.X86_64.returnAddress q = resume base := by
    simp only [ByteComparison.X86_64.returnAddress, same.memory, same.stack]
    exact returnCall
  have modelOut : ByteComparison.X86_64.outcome q = ByteComparison.X86_64.outcome v := by
    unfold ByteComparison.X86_64.outcome ByteComparison.X86_64.job
    simp only [same.job, sameRight, same.memory, ByteEquality.X86_64.leftRegion,
      ByteEquality.X86_64.rightRegion, same.leftBase, same.rightBase]
  have calls : ByteComparison.X86_64.callsLeaf q = ByteComparison.X86_64.callsLeaf v := by
    simp only [ByteComparison.X86_64.callsLeaf, same.job, sameRight]
  obtain ⟨b, path, abi, finalMemory, _, _⟩ := ByteComparison.X86_64.traced_invocation actual
  have finishedMemory : b.mem = ByteComparison.X86_64.resultMemory c v
      (ByteComparison.X86_64.outcome v) (ByteComparison.X86_64.callsLeaf v) := by
    rw [finalMemory, modelOut, calls]
    simp only [ByteComparison.X86_64.resultMemory, ByteComparison.X86_64.savedMemory,
      same.memory, same.resultBase, ByteComparison.X86_64.callSlot, same.stack]
  obtain ⟨image, link, output⟩ := comparedMemory e small (ByteComparison.X86_64.callsLeaf v)
  rw [← finishedMemory] at image link output
  have stack : b.regs.rsp = job s := by
    rw [abi.2.2.1, same.stack]
    change s.regs.rsp - 64#64 + 8#64 = s.regs.rsp - 56#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨t, finish, returned, retained, normal, sp, status⟩ :=
    finishRun e image stack (abi.1.trans modelRet) link abi.2.1
  have run := front.prepend (body.prepend
    (prependCompare path (finish.prepend (.done t))))
  rw [comparatorLog] at run
  exact ⟨t, by simpa only [trace, if_pos small, List.map_cons, List.map_nil,
    List.append_assoc, List.append_nil] using run,
    retained.symm ▸ output, status, returned, normal, sp, retained.trans finishedMemory⟩

end Libp2p.MsIs.X86_64
