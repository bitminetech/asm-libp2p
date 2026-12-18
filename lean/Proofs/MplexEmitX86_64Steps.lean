import Proofs.MplexEmitX86_64Group0
import Proofs.MplexEmitX86_64Group16
import Proofs.MplexEmitX86_64Group32
import Proofs.MplexEmitX86_64Group48
import Proofs.MplexEmitX86_64Group64
import Proofs.MplexEmitX86_64Group80
import Proofs.MplexEmitX86_64Group96
import Proofs.MplexEmitX86_64Group112
import Proofs.MplexEmitX86_64Group128
import Proofs.MplexEmitX86_64Group144
import Proofs.MplexEmitX86_64Group160

namespace Libp2p.MplexEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionEffect (i : Fin 166) (s : Cpu) (running : s.ms = none)
    (call98 : i.val = 98 → canonical (s.rip + 18446744073709550012#64) = true)
    (call147 : i.val = 147 → canonical (s.rip + 18446744073709549875#64) = true)
    (returning : i.val = 165 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alts : (0 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 32) ∨ (32 ≤ i.val ∧ i.val < 48) ∨ (48 ≤ i.val ∧ i.val < 64) ∨ (64 ≤ i.val ∧ i.val < 80) ∨ (80 ≤ i.val ∧ i.val < 96) ∨ (96 ≤ i.val ∧ i.val < 112) ∨ (112 ≤ i.val ∧ i.val < 128) ∨ (128 ≤ i.val ∧ i.val < 144) ∨ (144 ≤ i.val ∧ i.val < 160) ∨ (160 ≤ i.val ∧ i.val < 166) := by omega
  rcases alts with h | h | h | h | h | h | h | h | h | h | h
  · exact instructionGroup0 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup16 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup32 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup48 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup64 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup80 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup96 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup112 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup128 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup144 i h.1 h.2 s running call98 call147 returning
  · exact instructionGroup160 i h.1 h.2 s running call98 call147 returning

end Libp2p.MplexEmit.X86_64
