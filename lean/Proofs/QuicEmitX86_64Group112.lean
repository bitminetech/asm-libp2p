import Proofs.QuicEmitX86_64Step112

namespace Libp2p.QuicEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup112 (i : Fin 176) (lo : 112 ≤ i.val) (hi : i.val < 128) (s : Cpu) (running : s.ms = none)
    (call23 : i.val = 23 → canonical (s.rip + 18446744073709519504#64) = true)
    (call38 : i.val = 38 → canonical (s.rip + 18446744073709519263#64) = true)
    (call56 : i.val = 56 → canonical (s.rip + 18446744073709471753#64) = true)
    (call79 : i.val = 79 → canonical (s.rip + 18446744073709519046#64) = true)
    (call97 : i.val = 97 → canonical (s.rip + 18446744073709518994#64) = true)
    (call126 : i.val = 126 → canonical (s.rip + 18446744073709480890#64) = true)
    (call143 : i.val = 143 → canonical (s.rip + 18446744073709518787#64) = true)
    (returning : i.val = 175 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  obtain ⟨i,hi176⟩ := i
  change 112 ≤ i at lo
  change i < 128 at hi
  have bounds : i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect112 s running
  · exact instructionEffect113 s running
  · exact instructionEffect114 s running
  · exact instructionEffect115 s running
  · exact instructionEffect116 s running
  · exact instructionEffect117 s running
  · exact instructionEffect118 s running
  · exact instructionEffect119 s running
  · exact instructionEffect120 s running
  · exact instructionEffect121 s running
  · exact instructionEffect122 s running
  · exact instructionEffect123 s running
  · exact instructionEffect124 s running
  · exact instructionEffect125 s running
  · exact instructionEffect126 s running (call126 rfl)
  · exact instructionEffect127 s running

end Libp2p.QuicEmit.X86_64
