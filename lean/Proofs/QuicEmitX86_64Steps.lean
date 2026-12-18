import Proofs.QuicEmitX86_64Group0
import Proofs.QuicEmitX86_64Group16
import Proofs.QuicEmitX86_64Group32
import Proofs.QuicEmitX86_64Group48
import Proofs.QuicEmitX86_64Group64
import Proofs.QuicEmitX86_64Group80
import Proofs.QuicEmitX86_64Group96
import Proofs.QuicEmitX86_64Group112
import Proofs.QuicEmitX86_64Group128
import Proofs.QuicEmitX86_64Group144
import Proofs.QuicEmitX86_64Group160

namespace Libp2p.QuicEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionEffect (i : Fin 176) (s : Cpu) (running : s.ms = none)
    (call23 : i.val = 23 → canonical (s.rip + 18446744073709519504#64) = true)
    (call38 : i.val = 38 → canonical (s.rip + 18446744073709519263#64) = true)
    (call56 : i.val = 56 → canonical (s.rip + 18446744073709471753#64) = true)
    (call79 : i.val = 79 → canonical (s.rip + 18446744073709519046#64) = true)
    (call97 : i.val = 97 → canonical (s.rip + 18446744073709518994#64) = true)
    (call126 : i.val = 126 → canonical (s.rip + 18446744073709480890#64) = true)
    (call143 : i.val = 143 → canonical (s.rip + 18446744073709518787#64) = true)
    (returning : i.val = 175 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alts : (0 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 32) ∨ (32 ≤ i.val ∧ i.val < 48) ∨ (48 ≤ i.val ∧ i.val < 64) ∨ (64 ≤ i.val ∧ i.val < 80) ∨ (80 ≤ i.val ∧ i.val < 96) ∨ (96 ≤ i.val ∧ i.val < 112) ∨ (112 ≤ i.val ∧ i.val < 128) ∨ (128 ≤ i.val ∧ i.val < 144) ∨ (144 ≤ i.val ∧ i.val < 160) ∨ (160 ≤ i.val ∧ i.val < 176) := by omega
  rcases alts with h | h | h | h | h | h | h | h | h | h | h
  · exact instructionGroup0 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup16 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup32 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup48 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup64 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup80 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup96 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup112 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup128 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup144 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning
  · exact instructionGroup160 i h.1 h.2 s running call23 call38 call56 call79 call97 call126 call143 returning

end Libp2p.QuicEmit.X86_64
