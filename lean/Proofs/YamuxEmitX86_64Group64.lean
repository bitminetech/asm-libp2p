import Proofs.YamuxEmitX86_64Step64

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup64 (i : Fin 231) (lo : 64 ≤ i.val) (hi : i.val < 80) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi231⟩ := i
  change 64 ≤ i at lo
  change i < 80 at hi
  have bounds : i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect64 s running
  · exact instructionEffect65 s running
  · exact instructionEffect66 s running
  · exact instructionEffect67 s running
  · exact instructionEffect68 s running
  · exact instructionEffect69 s running
  · exact instructionEffect70 s running
  · exact instructionEffect71 s running
  · exact instructionEffect72 s running
  · exact instructionEffect73 s running
  · exact instructionEffect74 s running
  · exact instructionEffect75 s running
  · exact instructionEffect76 s running
  · exact instructionEffect77 s running
  · exact instructionEffect78 s running
  · exact instructionEffect79 s running

end Libp2p.YamuxEmit.X86_64
