import Proofs.CopyX86_64Shadow
import Proofs.VarintPutX86_64Concurrency

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe observe_mem RelatedPatch ReadEq
  readEq_patch writeN_commute may_readN return_mem_change)

def NoTouch (s : Cpu) (site : Site) (peer : Val) : Prop :=
  let event := observe s instructions[site.val]!
  (∀ p n, event.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p n, event.write = some (p, n) → ∀ i < n, peer ≠ p + BitVec.ofNat 64 i)

private theorem readPatched {m m' : Mem} {a p : Val} {b : BitVec 8} {n : Nat}
    (memory : ReadEq m' (m.write a b))
    (spares : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    m'.readN p n = m.readN p n := by
  apply may_readN
  intro i hi
  rw [memory, Mem.read_write_ne _ _ _ _ (spares i hi)]

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepPatch {s t : Cpu} {peer : Val} {b : BitVec 8} (site : Site)
    (related : RelatedPatch s t peer b) (live : s.ms = none) (spares : NoTouch s site peer) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) peer b := by
  let memory := t.mem
  have shape : t = {s with mem := memory} := related.1
  have bytes : ReadEq memory (s.mem.write peer b) := related.2
  rw [shape]
  have bound : site.val < 54 := site.isLt
  have cases :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 ∨ site.val = 27 ∨ site.val = 28 ∨ site.val = 29 ∨
    site.val = 30 ∨ site.val = 31 ∨ site.val = 32 ∨ site.val = 33 ∨ site.val = 34 ∨
    site.val = 35 ∨ site.val = 36 ∨ site.val = 37 ∨ site.val = 38 ∨ site.val = 39 ∨
    site.val = 40 ∨ site.val = 41 ∨ site.val = 42 ∨ site.val = 43 ∨ site.val = 44 ∨
    site.val = 45 ∨ site.val = 46 ∨ site.val = 47 ∨ site.val = 48 ∨ site.val = 49 ∨
    site.val = 50 ∨ site.val = 51 ∨ site.val = 52 ∨ site.val = 53 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    unfold NoTouch at spares
    rw [h] at spares ⊢
    simp only [instructions, List.getElem!_cons_succ, List.getElem!_cons_zero] at spares ⊢
  all_goals
    try
      have readStack : memory.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
        apply readPatched bytes
        exact spares.1 _ _ rfl
      rw [return_mem_change s memory live readStack]
      exact ⟨rfl, bytes⟩
  all_goals
    simp [observe, Ea.addr, Ea.offset, Regs.get] at spares
  all_goals
    try
      have readInput := readPatched bytes spares
      simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.getReg,
        Regs.get, Ea.addr, Ea.offset, Mem.readSize, Size.bytes, readInput, bytes]
  all_goals
    try simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, fullMask, apply_ite]
  all_goals
    first
    | exact bytes
    | exact writeN_commute bytes _ _ _ spares
    | simp [Mem.writeSize, Size.bytes]; exact writeN_commute bytes _ _ _ spares
    | (repeat' (split <;> simp_all [bytes]))

  · have byte : memory.readN s.regs.rsi 1 = s.mem.readN s.regs.rsi 1 := by
      apply readPatched bytes
      intro i hi
      have zero : i = 0 := by omega
      subst i
      simpa using spares
    simp [Cpu.readMem, Mem.readSize, Size.bytes, byte, bytes]
  · change ReadEq (memory.writeN s.regs.rdx _ 1) ((s.mem.writeN s.regs.rdx _ 1).write peer b)
    apply writeN_commute bytes
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa using spares

end Libp2p.Copy.X86_64
