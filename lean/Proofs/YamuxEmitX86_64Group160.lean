import Proofs.YamuxEmitX86_64Step160

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup160 (i : Fin 231) (lo : 160 ≤ i.val) (hi : i.val < 176) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi231⟩ := i
  change 160 ≤ i at lo
  change i < 176 at hi
  have bounds : i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect160 s running
  · exact instructionEffect161 s running
  · exact instructionEffect162 s running
  · exact instructionEffect163 s running
  · exact instructionEffect164 s running
  · exact instructionEffect165 s running
  · exact instructionEffect166 s running
  · exact instructionEffect167 s running
  · exact instructionEffect168 s running (call168 rfl)
  · exact instructionEffect169 s running
  · exact instructionEffect170 s running
  · exact instructionEffect171 s running
  · exact instructionEffect172 s running
  · exact instructionEffect173 s running
  · exact instructionEffect174 s running
  · exact instructionEffect175 s running

end Libp2p.YamuxEmit.X86_64
