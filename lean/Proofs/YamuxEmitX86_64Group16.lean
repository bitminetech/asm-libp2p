import Proofs.YamuxEmitX86_64Step16

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup16 (i : Fin 231) (lo : 16 ≤ i.val) (hi : i.val < 32) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi231⟩ := i
  change 16 ≤ i at lo
  change i < 32 at hi
  have bounds : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running

end Libp2p.YamuxEmit.X86_64
