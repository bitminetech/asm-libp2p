import Proofs.YamuxEmitX86_64Step192

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup192 (i : Fin 231) (lo : 192 ≤ i.val) (hi : i.val < 208) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi231⟩ := i
  change 192 ≤ i at lo
  change i < 208 at hi
  have bounds : i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect192 s running
  · exact instructionEffect193 s running
  · exact instructionEffect194 s running
  · exact instructionEffect195 s running
  · exact instructionEffect196 s running
  · exact instructionEffect197 s running
  · exact instructionEffect198 s running
  · exact instructionEffect199 s running
  · exact instructionEffect200 s running
  · exact instructionEffect201 s running
  · exact instructionEffect202 s running
  · exact instructionEffect203 s running
  · exact instructionEffect204 s running (call204 rfl)
  · exact instructionEffect205 s running
  · exact instructionEffect206 s running
  · exact instructionEffect207 s running

end Libp2p.YamuxEmit.X86_64
