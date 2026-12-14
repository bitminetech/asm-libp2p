import Proofs.PeerFindX86_64Call

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintPut.X86_64 (readEq_patch writeN_commute may_readN return_mem_change)

private theorem readPatched {m m' : Mem} {a p : Val} {b : BitVec 8} {n : Nat}
    (memory : ReadEq m' (m.write a b))
    (spares : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    m'.readN p n = m.readN p n := by
  apply may_readN
  intro i hi
  rw [memory, Mem.read_write_ne _ _ _ _ (spares i hi)]

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

local macro "patch_simp " "[" h:ident "," extra:ident "]" : tactic => `(tactic|
  simp [RelatedPatch, step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.setRipChecked, Cpu.push, Cpu.popValue, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset,
    Mem.readSize, Size.bytes, Value.trunc, Size.mask, $h:term, $extra:term])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
set_option linter.unusedSimpArgs false in
theorem stepPatch {s t : Cpu} {peer : Val} {b : BitVec 8} (inst : Instr) (site : inst ∈ instructions)
    (related : RelatedPatch s t peer b) (live : s.ms = none) (spares : Spares (peer,b) (observe s inst)) :
    RelatedPatch (step inst s) (step inst t) peer b := by
  let memory := t.mem
  have shape : t = {s with mem := memory} := related.1
  have bytes : ReadEq memory (s.mem.write peer b) := related.2
  rw [shape]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd,
    List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Spares at spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    repeat' first | split | exact ⟨rfl, bytes⟩ | exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    repeat' first | split | exact ⟨rfl, bytes⟩ | exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    split
    · simp [observe] at spares
      exact ⟨rfl, writeN_commute bytes _ _ _ spares⟩
    · exact ⟨rfl, bytes⟩
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    repeat' first | split | exact ⟨rfl, bytes⟩ | exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    repeat' first | split | exact ⟨rfl, bytes⟩ | exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    repeat' first | split | exact ⟨rfl, bytes⟩ | exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    patch_simp [live, fullMask]
    simp only [Mem.writeSize, Size.bytes]
    exact writeN_commute bytes _ _ _ spares
  · patch_simp [live, fullMask]
    exact bytes
  · patch_simp [live, fullMask]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get] at spares
    have readInput := readPatched bytes spares
    patch_simp [live, readInput]
    exact bytes
  · have readStack : memory.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply readPatched bytes
      exact spares.1 _ _ rfl
    rw [return_mem_change s memory live readStack]
    refine ⟨rfl, ?_⟩
    have unchanged : (step ⟨.ret, 1⟩ s).mem = s.mem := by
      simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
      split <;> rfl
    rw [unchanged]
    exact bytes

theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> first | rfl | exact VarintPut.X86_64.observe_mem _ _ _

#print axioms stepPatch

end Libp2p.PeerFind.X86_64
