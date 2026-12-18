import Proofs.YamuxEmitX86_64Step176

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup176 (i : Fin 231) (lo : 176 ≤ i.val) (hi : i.val < 192) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi231⟩ := i
  change 176 ≤ i at lo
  change i < 192 at hi
  have bounds : i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect176 s running
  · exact instructionEffect177 s running
  · exact instructionEffect178 s running
  · exact instructionEffect179 s running
  · exact instructionEffect180 s running
  · exact instructionEffect181 s running
  · exact instructionEffect182 s running
  · exact instructionEffect183 s running
  · exact instructionEffect184 s running
  · exact instructionEffect185 s running
  · exact instructionEffect186 s running
  · exact instructionEffect187 s running
  · exact instructionEffect188 s running
  · exact instructionEffect189 s running
  · exact instructionEffect190 s running
  · exact instructionEffect191 s running

end Libp2p.YamuxEmit.X86_64
