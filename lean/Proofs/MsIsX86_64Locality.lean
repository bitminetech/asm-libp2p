import Proofs.MsIsX86_64Invocation
import Proofs.QCloseX86_64Locality

namespace Libp2p.MsIs.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation RelatedPatch ReadEq
  readEq_patch writeN_commute may_readN return_mem_change)

def NoTouch (s : Cpu) (site : Fin 21) (peer : Val) : Prop :=
  let event := observe s instructions[site.val]!
  (∀ p n, event.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p n, event.write = some (p, n) → ∀ i < n, peer ≠ p + BitVec.ofNat 64 i)

macro "mplexPeer " name:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ name.getId))

macro "qclosePeer " name:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.QCloseX86_64Locality 0
  pure (Lean.mkIdent (pre ++ `Libp2p.QClose.X86_64 ++ name.getId))

set_option linter.unusedSimpArgs false in
private theorem neutral (s : Cpu) (live : s.ms = none) (m : Mem) (j : Nat)
    (which : j = 3 ∨ j = 4 ∨ j = 7 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 18) :
    step instructions[j]! {s with mem := m} = {step instructions[j]! s with mem := m} := by
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, sites, List.map_cons, List.map_nil, List.getElem!_cons_succ,
      List.getElem!_cons_zero]
  all_goals
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get]
  cases branch : Cc.a.eval s.flags <;>
    cases target : canonical (s.rip + 2#64 + 64#64) <;> simp [branch, target]

private theorem patchNeutral {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (live : s.ms = none) (j : Nat)
    (which : j = 3 ∨ j = 4 ∨ j = 7 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 18) :
    RelatedPatch (step instructions[j]! s) (step instructions[j]! t) a b := by
  let m := t.mem
  rw [show t = {s with mem := m} from related.1, neutral s live m j which]
  have mem := congrArg Cpu.mem (neutral s live s.mem j which)
  change (step instructions[j]! s).mem = s.mem at mem
  refine ⟨rfl, ?_⟩
  change ReadEq m ((step instructions[j]! s).mem.write a b)
  rw [mem]
  exact related.2

set_option linter.unusedSimpArgs false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepPatch {s t : Cpu} {peer : Val} {b : BitVec 8} (site : Fin 21)
    (related : RelatedPatch s t peer b) (live : s.ms = none) (spares : NoTouch s site peer) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) peer b := by
  rcases site with ⟨i, fits⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mplexPeer peer_neutral) related live .rsp false 56
  · exact (qclosePeer peer_load) related live .r8 .rdx 0 3 (spares.1 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · apply (qclosePeer peer_store) related live {base := some .rcx} rfl 0 (.imm 0) 7
      (by intro m; rfl) rfl
    intro j hj hit
    exact spares.2 _ _ rfl j hj hit.symm
  · exact patchNeutral related live 3 (by decide)
  · exact patchNeutral related live 4 (by decide)
  · exact (qclosePeer peer_load) related live .r9 .rdi 16 4 (spares.1 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact (qclosePeer peer_load) related live .r10 .rdi 8 4 (spares.1 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact patchNeutral related live 7 (by decide)
  · apply (qclosePeer peer_store) related live {base := some .rsp} rfl 136 (.imm 136) 8
      (by intro m; rfl) rfl
    intro j hj hit
    exact spares.2 _ _ rfl j hj hit.symm
  · exact (mplexPeer peer_spill) related live .r9 8 5 (spares.2 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact (mplexPeer peer_spill) related live .r8 16 5 (spares.2 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · apply (qclosePeer peer_store) related live {base := some .rsp, disp := 24} rfl 0 (.imm 0) 9
      (by intro m; rfl) rfl
    intro j hj hit
    exact spares.2 _ _ rfl j hj hit.symm
  · exact (mplexPeer peer_spill) related live .r10 32 5 (spares.2 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact (mplexPeer peer_spill) related live .r8 40 5 (spares.2 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact patchNeutral related live 14 (by decide)
  · exact patchNeutral related live 15 (by decide)
  · exact patchNeutral related live 16 (by decide)
  · exact (mplexPeer peer_call) related live (-26487) (spares.2 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))
  · exact patchNeutral related live 18 (by decide)
  · exact (mplexPeer peer_neutral) related live .rsp true 56
  · exact (mplexPeer peer_return) related live (spares.1 _ _ (by simp [instructions, sites, observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]))

end Libp2p.MsIs.X86_64
