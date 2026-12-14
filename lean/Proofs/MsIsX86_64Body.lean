import Proofs.MsIsX86_64Setup

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem jobAt (s : Cpu) : job s = (frame s).base + 24#64 := by
  unfold job frame
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem callAt (s : Cpu) : callStack s = (frame s).base + 16#64 := by
  unfold callStack frame
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem job_write_apart {base : Val} {s : Cpu} (entry : Entry base s)
    (off : Nat) (fit : off + 8 ≤ 48) :
    Disjoint base image.length (job s + BitVec.ofNat 64 off) 8 := by
  let text : Region := ⟨base, image.length⟩
  have listed : text ∈ codeRegions base := by simp [codeRegions, text]
  intro a code writes
  have within : Span (frame s).base (frame s).size a := by
    rw [jobAt, BitVec.add_assoc, ← BitVec.ofNat_add] at writes
    exact subspan (show 24 + off + 8 ≤ (frame s).size by change 24 + off + 8 ≤ 88; omega) writes
  exact entry.framePrivate text (List.mem_append_right _ listed) a
    (span_contains (frame_valid entry) within)
    (span_contains (entry.validCode text listed) code)

private theorem readHeader {base : Val} {s : Cpu} (entry : Entry base s)
    (off : Nat) (fit : off + 8 ≤ 160) :
    (clearResult s).readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  have apart := resultDisjoint entry
    (r := recordRegion s) (by simp) entry.recordValid
  exact readWord_disjoint _ _ _ _ (fun a word out => apart a (subspan fit word) out)

theorem bodyRun {base : Val} {s u : Cpu} (e : Entry base s)
    (regs : u.regs = {s.regs with rsp := job s, r8 := count s})
    (mem : u.mem = clearResult s) (pc : u.rip = base + 23) (live : u.ms = none) :
    ∃ t, LocalRun base ((List.range' 5 13).map (wrapperObserve base s)) u t ∧
      t.rip = callee base ∧ t.mem = callMemory base s ∧ t.ms = none ∧
      t.regs = {(calleeInput base s).regs with r8 := count s, r9 := header s, r10 := held s - header s} := by
  have h16 := readHeader e 16 (by decide)
  have h8 := readHeader e 8 (by decide)
  have compareMember : (⟨callee base, ByteComparison.x86Bytes.length⟩ : Region) ∈
      codeRegions base := by simp [codeRegions]
  have canonicalCallee : canonical (callee base) = true :=
    e.canonicalCode _ compareMember _ (span_contains (e.validCode _ compareMember)
      ⟨0, by change 0 < ByteComparison.x86Bytes.length; decide, (BitVec.add_zero _).symm⟩)
  generalize h5 : step instructions[5]! u = t5
  have e5 : t5.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s} ∧
      t5.mem = u.mem ∧ t5.rip = base + 27 ∧ t5.ms = none := by
    rw [← h5]
    simpa [regs, pc, Regs.get, Regs.set, BitVec.add_assoc, h16, header, mem] using QClose.X86_64.load_word u live .r9 .rdi 16 4
  generalize h6 : step instructions[6]! t5 = t6
  have e6 : t6.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s, r10 := held s} ∧
      t6.mem = t5.mem ∧ t6.rip = base + 31 ∧ t6.ms = none := by
    rw [← h6]
    simpa [e5.1, e5.2.2.1, Regs.get, Regs.set, BitVec.add_assoc, h8, held, e5.2.1, mem] using QClose.X86_64.load_word t5 e5.2.2.2 .r10 .rdi 8 4
  generalize h7 : step instructions[7]! t6 = t7
  have e7 : t7.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s, r10 := held s - header s} ∧
      t7.mem = t6.mem ∧ t7.rip = base + 34 ∧ t7.ms = none := by
    rw [← h7]
    simpa [e6.1, e6.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using subtractHeader t6 e6.2.2.2
  generalize h8 : step instructions[8]! t7 = t8
  have e8 : t8.regs = t7.regs ∧
      t8.mem = t7.mem.writeSize .q (job s + 0#64) 136 ∧ t8.rip = base + 42 ∧ t8.ms = none := by
    rw [← h8]
    simpa [and_comm, and_left_comm, and_assoc, e7.1, e7.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using QClose.X86_64.spill_immediate t7 e7.2.2.2 0 136 8
  generalize h9 : step instructions[9]! t8 = t9
  have e9 : t9.regs = t8.regs ∧
      t9.mem = t8.mem.writeSize .q (job s + 8#64) (header s) ∧ t9.rip = base + 47 ∧ t9.ms = none := by
    rw [← h9]
    simpa [and_comm, and_left_comm, and_assoc, e8.1, e7.1, e8.2.2.1, Regs.get, Regs.set, BitVec.add_assoc, h16, header] using MplexHeader.X86_64.spill t8 e8.2.2.2 .r9 8 5
  generalize h10 : step instructions[10]! t9 = t10
  have e10 : t10.regs = t9.regs ∧
      t10.mem = t9.mem.writeSize .q (job s + 16#64) (count s) ∧ t10.rip = base + 52 ∧ t10.ms = none := by
    rw [← h10]
    simpa [and_comm, and_left_comm, and_assoc, e9.1, e8.1, e7.1, e9.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using MplexHeader.X86_64.spill t9 e9.2.2.2 .r8 16 5
  generalize h11 : step instructions[11]! t10 = t11
  have e11 : t11.regs = t10.regs ∧
      t11.mem = t10.mem.writeSize .q (job s + 24#64) 0 ∧ t11.rip = base + 61 ∧ t11.ms = none := by
    rw [← h11]
    simpa [and_comm, and_left_comm, and_assoc, e10.1, e9.1, e8.1, e7.1, e10.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using QClose.X86_64.spill_immediate t10 e10.2.2.2 24 0 9
  generalize h12 : step instructions[12]! t11 = t12
  have e12 : t12.regs = t11.regs ∧
      t12.mem = t11.mem.writeSize .q (job s + 32#64) (held s - header s) ∧ t12.rip = base + 66 ∧ t12.ms = none := by
    rw [← h12]
    simpa [and_comm, and_left_comm, and_assoc, e11.1, e10.1, e9.1, e8.1, e7.1, e11.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using MplexHeader.X86_64.spill t11 e11.2.2.2 .r10 32 5
  generalize h13 : step instructions[13]! t12 = t13
  have e13 : t13.regs = t12.regs ∧
      t13.mem = t12.mem.writeSize .q (job s + 40#64) (count s) ∧ t13.rip = base + 71 ∧ t13.ms = none := by
    rw [← h13]
    simpa [and_comm, and_left_comm, and_assoc, e12.1, e11.1, e10.1, e9.1, e8.1, e7.1, e12.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using MplexHeader.X86_64.spill t12 e12.2.2.2 .r8 40 5
  generalize h14 : step instructions[14]! t13 = t14
  have e14 : t14.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s, r10 := held s - header s, rdx := s.regs.rsi} ∧
      t14.mem = t13.mem ∧ t14.rip = base + 74 ∧ t14.ms = none := by
    rw [← h14]
    simpa [e13.1, e12.1, e11.1, e10.1, e9.1, e8.1, e7.1, e13.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using QClose.X86_64.move_register t13 e13.2.2.2 .rdx .rsi 3
  generalize h15 : step instructions[15]! t14 = t15
  have e15 : t15.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s, r10 := held s - header s, rdx := s.regs.rsi, rsi := leftBase s} ∧
      t15.mem = t14.mem ∧ t15.rip = base + 78 ∧ t15.ms = none := by
    rw [← h15]
    simpa [e14.1, e14.2.2.1, Regs.get, Regs.set, BitVec.add_assoc, leftBase] using effectiveAddress t14 e14.2.2.2 .rsi .rdi 24 4
  generalize h16 : step instructions[16]! t15 = t16
  have e16 : t16.regs = {s.regs with rsp := job s, r8 := count s, r9 := header s, r10 := held s - header s, rdx := s.regs.rsi, rsi := leftBase s, rdi := job s} ∧
      t16.mem = t15.mem ∧ t16.rip = base + 82 ∧ t16.ms = none := by
    rw [← h16]
    simpa [e15.1, e15.2.2.1, Regs.get, Regs.set, BitVec.add_assoc] using effectiveAddress t15 e15.2.2.2 .rdi .rsp 0 4
  have preCall : t16.rip + 5#64 = resume base := by
    rw [e16.2.2.1, BitVec.add_assoc]
    rfl
  have callCanonical : canonical (t16.rip + 5#64 + (-26487#64)) = true := by
    rw [preCall, call_target]
    exact canonicalCallee
  have stackCall : t16.regs.rsp - 8#64 = callStack s := by
    rw [e16.1]
    change (s.regs.rsp - 56) - 8 = s.regs.rsp - 64
    rw [BitVec.sub_sub]
    rfl
  have stackWord : job s - 8#64 = callStack s := by simpa only [e16.1] using stackCall
  generalize h17 : step instructions[17]! t16 = t17
  have e17 : t17.rip = callee base ∧
      t17.regs = {t16.regs with rsp := callStack s} ∧
      t17.mem = t16.mem.writeSize .q (callStack s) (resume base) ∧ t17.ms = none := by
    rw [← h17]
    have eff := MplexHeader.X86_64.call_effect t16 e16.2.2.2 (-26487#64) callCanonical
    exact ⟨(eff.1.trans (congrArg (· + (-26487#64)) preCall)).trans (call_target base),
      eff.2.1.trans (congrArg (fun sp => {t16.regs with rsp := sp}) stackCall),
      eff.2.2.1.trans (by rw [stackCall, preCall]), eff.2.2.2⟩
  have member : (⟨base, image.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]
  have apart := resultDisjoint e (List.mem_append_right _ member) (e.validCode _ member)
  have a0 : Agree u.mem s.mem base image.length := by
    rw [mem]
    exact (show Agree s.mem s.mem base image.length from fun _ _ => rfl).writeWord apart
  have a5 : Agree t5.mem s.mem base image.length := by
    rw [e5.2.1]
    exact a0
  have a6 : Agree t6.mem s.mem base image.length := by
    rw [e6.2.1]
    exact a5
  have a7 : Agree t7.mem s.mem base image.length := by
    rw [e7.2.1]
    exact a6
  have a8 : Agree t8.mem s.mem base image.length := by
    rw [e8.2.1]
    exact a7.writeWord (job_write_apart e 0 (by decide))
  have a9 : Agree t9.mem s.mem base image.length := by
    rw [e9.2.1]
    exact a8.writeWord (job_write_apart e 8 (by decide))
  have a10 : Agree t10.mem s.mem base image.length := by
    rw [e10.2.1]
    exact a9.writeWord (job_write_apart e 16 (by decide))
  have a11 : Agree t11.mem s.mem base image.length := by
    rw [e11.2.1]
    exact a10.writeWord (job_write_apart e 24 (by decide))
  have a12 : Agree t12.mem s.mem base image.length := by
    rw [e12.2.1]
    exact a11.writeWord (job_write_apart e 32 (by decide))
  have a13 : Agree t13.mem s.mem base image.length := by
    rw [e13.2.1]
    exact a12.writeWord (job_write_apart e 40 (by decide))
  have a14 : Agree t14.mem s.mem base image.length := by
    rw [e14.2.1]
    exact a13
  have a15 : Agree t15.mem s.mem base image.length := by
    rw [e15.2.1]
    exact a14
  have a16 : Agree t16.mem s.mem base image.length := by
    rw [e16.2.1]
    exact a15
  refine ⟨t17, ?_, e17.1, ?_, e17.2.2.2, ?_⟩
  ·
    have l5 := atSite (o := wrapperObserve base s 5) 5
      (image_agree a0 e.wrapper) live
      (show u.rip = site base 5 by simp [pc, site, offsets]) h5
      (by
        change observe u instructions[5]! = _
        simp [show instructions[5]! = (⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 16}), 4⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, pc,
        regs, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l6 := atSite (o := wrapperObserve base s 6) 6
      (image_agree a5 e.wrapper) e5.2.2.2
      (show t5.rip = site base 6 by simp [e5.2.2.1, site, offsets]) h6
      (by
        change observe t5 instructions[6]! = _
        simp [show instructions[6]! = (⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e5.2.2.1,
        e5.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l7 := atSite (o := wrapperObserve base s 7) 7
      (image_agree a6 e.wrapper) e6.2.2.2
      (show t6.rip = site base 7 by simp [e6.2.2.1, site, offsets]) h7
      (by
        change observe t6 instructions[7]! = _
        simp [show instructions[7]! = (⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e6.2.2.1,
        e6.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l8 := atSite (o := wrapperObserve base s 8) 8
      (image_agree a7 e.wrapper) e7.2.2.2
      (show t7.rip = site base 8 by simp [e7.2.2.1, site, offsets]) h8
      (by
        change observe t7 instructions[8]! = _
        simp [show instructions[8]! = (⟨.mov .q (.mem {base := some .rsp}) (.imm 136), 8⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e7.2.2.1,
        e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l9 := atSite (o := wrapperObserve base s 9) 9
      (image_agree a8 e.wrapper) e8.2.2.2
      (show t8.rip = site base 9 by simp [e8.2.2.1, site, offsets]) h9
      (by
        change observe t8 instructions[9]! = _
        simp [show instructions[9]! = (⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e8.2.2.1,
        e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l10 := atSite (o := wrapperObserve base s 10) 10
      (image_agree a9 e.wrapper) e9.2.2.2
      (show t9.rip = site base 10 by simp [e9.2.2.1, site, offsets]) h10
      (by
        change observe t9 instructions[10]! = _
        simp [show instructions[10]! = (⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e9.2.2.1,
        e9.1, e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l11 := atSite (o := wrapperObserve base s 11) 11
      (image_agree a10 e.wrapper) e10.2.2.2
      (show t10.rip = site base 11 by simp [e10.2.2.1, site, offsets]) h11
      (by
        change observe t10 instructions[11]! = _
        simp [show instructions[11]! = (⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e10.2.2.1,
        e10.1, e9.1, e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l12 := atSite (o := wrapperObserve base s 12) 12
      (image_agree a11 e.wrapper) e11.2.2.2
      (show t11.rip = site base 12 by simp [e11.2.2.1, site, offsets]) h12
      (by
        change observe t11 instructions[12]! = _
        simp [show instructions[12]! = (⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r10), 5⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e11.2.2.1,
        e11.1, e10.1, e9.1, e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l13 := atSite (o := wrapperObserve base s 13) 13
      (image_agree a12 e.wrapper) e12.2.2.2
      (show t12.rip = site base 13 by simp [e12.2.2.1, site, offsets]) h13
      (by
        change observe t12 instructions[13]! = _
        simp [show instructions[13]! = (⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e12.2.2.1,
        e12.1, e11.1, e10.1, e9.1, e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l14 := atSite (o := wrapperObserve base s 14) 14
      (image_agree a13 e.wrapper) e13.2.2.2
      (show t13.rip = site base 14 by simp [e13.2.2.1, site, offsets]) h14
      (by
        change observe t13 instructions[14]! = _
        simp [show instructions[14]! = (⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e13.2.2.1,
        e13.1, e12.1, e11.1, e10.1, e9.1, e8.1, e7.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l15 := atSite (o := wrapperObserve base s 15) 15
      (image_agree a14 e.wrapper) e14.2.2.2
      (show t14.rip = site base 15 by simp [e14.2.2.1, site, offsets]) h15
      (by
        change observe t14 instructions[15]! = _
        simp [show instructions[15]! = (⟨.lea .q .rsi {base := some .rdi, disp := 24}, 4⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e14.2.2.1,
        e14.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l16 := atSite (o := wrapperObserve base s 16) 16
      (image_agree a15 e.wrapper) e15.2.2.2
      (show t15.rip = site base 16 by simp [e15.2.2.1, site, offsets]) h16
      (by
        change observe t15 instructions[16]! = _
        simp [show instructions[16]! = (⟨.lea .q .rdi {base := some .rsp}, 4⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e15.2.2.1,
        e15.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackCall] <;> rfl)
    have l17 := atSite (o := wrapperObserve base s 17) 17
      (image_agree a16 e.wrapper) e16.2.2.2
      (show t16.rip = site base 17 by simp [e16.2.2.1, site, offsets]) h17
      (by
        change observe t16 instructions[17]! = _
        simp [show instructions[17]! = (⟨.call (.rel (-26487)), 5⟩ : Instr) from rfl,
        observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e16.2.2.1,
        e16.1, Ea.addr, Ea.offset, Regs.get, Size.bytes, stackWord] <;> rfl)
    exact .next l5 (.next l6 (.next l7 (.next l8 (.next l9 (.next l10 (.next l11 (.next l12 (.next l13 (.next l14 (.next l15 (.next l16 (.next l17 (.done t17)))))))))))))
  · simp only [e17.2.2.1, e16.2.1, e15.2.1, e14.2.1, e13.2.1, e12.2.1, e11.2.1, e10.2.1, e9.2.1, e8.2.1, e7.2.1, e6.2.1, e5.2.1, mem, callMemory, jobMemory, BitVec.add_zero]
  · rw [e17.2.1, e16.1]
    rfl

end Libp2p.MsIs.X86_64
