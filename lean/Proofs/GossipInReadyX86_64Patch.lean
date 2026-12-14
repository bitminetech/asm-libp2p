import Proofs.GossipInReadyX86_64Finish

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open VarintLength.X86_64 (RelatedPatch may_readN writeN_commute)

private theorem patchedRead {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (ptr : Val)
    (safe : ∀ j < 8, ptr + BitVec.ofNat 64 j ≠ a) :
    t.mem.readSize .q ptr = s.mem.readSize .q ptr := by
  apply may_readN
  intro j hi
  rw [rel.2, Mem.read_write_ne _ _ _ _ (safe j hi)]

theorem indexedPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none)
    (safe : ∀ j < 8, s.regs.rdi + s.regs.rax + 56#64 + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[8]! s) (step instructions[8]! t) a b := by
  have same := patchedRead rel _ safe
  rw [rel.1]
  simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Cpu.getReg, Scale.toVal, Value.writeView, same]
  exact ⟨rfl, rel.2⟩

theorem maskPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none)
    (safe : ∀ j < 8, s.regs.rax + 72#64 + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[17]! s) (step instructions[17]! t) a b := by
  have same := patchedRead rel _ safe
  have live' : t.ms = none := (congrArg Cpu.ms rel.1).trans live
  constructor
  · rw [rel.1]
    simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, same]
  · have regs : t.regs = s.regs := by rw [rel.1]
    rw [(maskFlags s live).1, (maskFlags t live').1, regs, same]
    exact writeN_commute rel.2 _ _ 8 (fun j h eq => safe j h eq.symm)

end Libp2p.GossipInReady.X86_64
