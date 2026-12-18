import Proofs.QuicEmitX86_64Step144

namespace Libp2p.QuicEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup144 (i : Fin 176) (lo : 144 ≤ i.val) (hi : i.val < 160) (s : Cpu) (running : s.ms = none)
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
  change 144 ≤ i at lo
  change i < 160 at hi
  have bounds : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect144 s running
  · exact instructionEffect145 s running
  · exact instructionEffect146 s running
  · exact instructionEffect147 s running
  · exact instructionEffect148 s running
  · exact instructionEffect149 s running
  · exact instructionEffect150 s running
  · exact instructionEffect151 s running
  · exact instructionEffect152 s running
  · exact instructionEffect153 s running
  · exact instructionEffect154 s running
  · exact instructionEffect155 s running
  · exact instructionEffect156 s running
  · exact instructionEffect157 s running
  · exact instructionEffect158 s running
  · exact instructionEffect159 s running

end Libp2p.QuicEmit.X86_64
