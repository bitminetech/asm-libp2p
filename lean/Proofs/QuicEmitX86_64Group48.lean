import Proofs.QuicEmitX86_64Step48

namespace Libp2p.QuicEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionGroup48 (i : Fin 176) (lo : 48 ≤ i.val) (hi : i.val < 64) (s : Cpu) (running : s.ms = none)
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
  change 48 ≤ i at lo
  change i < 64 at hi
  have bounds : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases bounds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect48 s running
  · exact instructionEffect49 s running
  · exact instructionEffect50 s running
  · exact instructionEffect51 s running
  · exact instructionEffect52 s running
  · exact instructionEffect53 s running
  · exact instructionEffect54 s running
  · exact instructionEffect55 s running
  · exact instructionEffect56 s running (call56 rfl)
  · exact instructionEffect57 s running
  · exact instructionEffect58 s running
  · exact instructionEffect59 s running
  · exact instructionEffect60 s running
  · exact instructionEffect61 s running
  · exact instructionEffect62 s running
  · exact instructionEffect63 s running

end Libp2p.QuicEmit.X86_64
