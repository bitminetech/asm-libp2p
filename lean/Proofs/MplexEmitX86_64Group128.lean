import Proofs.MplexEmitX86_64Step128

namespace Libp2p.MplexEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup128 (i : Fin 166) (lo : 128 ≤ i.val) (hi : i.val < 144) (s : Cpu) (running : s.ms = none)
    (call98 : i.val = 98 → canonical (s.rip + 18446744073709550012#64) = true)
    (call147 : i.val = 147 → canonical (s.rip + 18446744073709549875#64) = true)
    (returning : i.val = 165 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi166⟩ := i
  change 128 ≤ i at lo
  change i < 144 at hi
  have bounds : i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect128 s running
  · exact instructionEffect129 s running
  · exact instructionEffect130 s running
  · exact instructionEffect131 s running
  · exact instructionEffect132 s running
  · exact instructionEffect133 s running
  · exact instructionEffect134 s running
  · exact instructionEffect135 s running
  · exact instructionEffect136 s running
  · exact instructionEffect137 s running
  · exact instructionEffect138 s running
  · exact instructionEffect139 s running
  · exact instructionEffect140 s running
  · exact instructionEffect141 s running
  · exact instructionEffect142 s running
  · exact instructionEffect143 s running

end Libp2p.MplexEmit.X86_64
