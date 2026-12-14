import Proofs.PeerFindX86_64Compare

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
open VarintLength.X86_64 (ambient)

theorem stage {base : Val} {s : Cpu} (pc : s.rip = base + 60) (live : s.ms = none)
    (code : Loaded base s.mem) (h : StackLayout base s.regs.rsp)
    (places : CodeAddresses base) :
    ∃ u, Run base (stageEvents base s.regs.rsp s.regs.r12) s u ∧
      Ready base s.regs.rsp (s.regs.r12 + 24) s.regs.rbx
        (s.mem.readSize .q (s.regs.r12 + 16)) s.regs.rbp u ∧
      Changes (innerStack s.regs.rsp) 128 s.mem u.mem ∧
      u.regs.rbx = s.regs.rbx ∧ u.regs.rbp = s.regs.rbp ∧
      u.regs.r12 = s.regs.r12 ∧ u.regs.r13 = s.regs.r13 ∧
      u.regs.r14 = s.regs.r14 ∧ u.regs.r15 = s.regs.r15 ∧ ambient u = ambient s := by
  let r := prepareRegs s.regs s.mem
  have p := prepare base s.regs s.mem code.wrapper
  obtain ⟨d, frame⟩ := descriptor base r s.mem code.wrapper h.descriptorCode.wrapper
  have saved := code.keep h.descriptorCode frame
  have start := (p.thenBlock d code.wrapper).thenBlock
    (invoke base r (descriptorMemory r s.mem) saved.wrapper) saved.wrapper
  obtain ⟨t, run, state, env⟩ := start s ⟨pc,live,rfl,rfl⟩ code.wrapper
  have jump := branch_to_comparator state.rip state.live
    (by rw [state.mem]; exact saved.wrapper) places.compare
  let u := compareEntry base t
  have sp : t.regs.rsp = s.regs.rsp := by rw [state.regs]; rfl
  have mem : u.mem = (descriptorMemory r s.mem).writeSize .q (s.regs.rsp - 8) (resume base) := by
    change t.mem.writeSize .q (t.regs.rsp - 8) (resume base) = _
    rw [sp,state.mem]
  have scratch : Changes (innerStack s.regs.rsp) 128 s.mem u.mem := by
    rw [mem]
    refine Changes.write ?_ 16 (by decide) ?_ _
    · exact frame.extend (off := 56) (by
        change s.regs.rsp + 32 = _
        unfold innerStack
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl) (by decide)
    · exact (BitVec.sub_add_cancel _ _).symm
  have regs : u.regs = {(invokeRegs r) with rsp := s.regs.rsp - 8} := by
    change {t.regs with rsp := t.regs.rsp - 8} = _
    rw [sp,state.regs]
  refine ⟨u, ?_, ?_, scratch, ?_, ?_, ?_, ?_, ?_, ?_, env⟩
  · unfold stageEvents
    have actual := run.append jump
    rw [sp] at actual
    exact actual
  · refine ⟨rfl, state.live, code.keep h.code scratch, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regs]; rfl
    · rw [regs]; rfl
    · rw [regs]; rfl
    · rw [regs]; rfl
    · rw [regs]
    · unfold ByteComparison.X86_64.returnAddress
      rw [mem,regs]
      exact readSize_writeSize_q _ _ _
    · rw [mem,regs]
      have change := (Changes.refl (s.regs.rsp - 8) 8 (descriptorMemory r s.mem)).write
        0 (by decide) (a := s.regs.rsp - 8) (BitVec.add_zero _).symm (resume base)
      exact (descriptor_fields r s.mem).keep (change.agree h.jobCaller)
  all_goals rw [regs]; rfl

end Libp2p.PeerFind.X86_64
