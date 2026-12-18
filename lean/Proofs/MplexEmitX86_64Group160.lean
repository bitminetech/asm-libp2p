import Proofs.MplexEmitX86_64Step160

namespace Libp2p.MplexEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup160 (i : Fin 166) (lo : 160 ≤ i.val) (hi : i.val < 166) (s : Cpu) (running : s.ms = none)
    (call98 : i.val = 98 → canonical (s.rip + 18446744073709550012#64) = true)
    (call147 : i.val = 147 → canonical (s.rip + 18446744073709549875#64) = true)
    (returning : i.val = 165 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi166⟩ := i
  change 160 ≤ i at lo
  change i < 166 at hi
  have bounds : i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect160 s running
  · exact instructionEffect161 s running
  · exact instructionEffect162 s running
  · exact instructionEffect163 s running
  · exact instructionEffect164 s running
  · exact instructionEffect165 s running (returning rfl)

end Libp2p.MplexEmit.X86_64
