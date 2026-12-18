import Proofs.YamuxEmitX86_64Group0
import Proofs.YamuxEmitX86_64Group16
import Proofs.YamuxEmitX86_64Group32
import Proofs.YamuxEmitX86_64Group48
import Proofs.YamuxEmitX86_64Group64
import Proofs.YamuxEmitX86_64Group80
import Proofs.YamuxEmitX86_64Group96
import Proofs.YamuxEmitX86_64Group112
import Proofs.YamuxEmitX86_64Group128
import Proofs.YamuxEmitX86_64Group144
import Proofs.YamuxEmitX86_64Group160
import Proofs.YamuxEmitX86_64Group176
import Proofs.YamuxEmitX86_64Group192
import Proofs.YamuxEmitX86_64Group208
import Proofs.YamuxEmitX86_64Group224

namespace Libp2p.YamuxEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem instructionEffect (i : Fin 231) (s : Cpu) (running : s.ms = none)
    (call43 : i.val = 43 → canonical (s.rip + 18446744073709551206#64) = true)
    (call80 : i.val = 80 → canonical (s.rip + 18446744073709551034#64) = true)
    (call113 : i.val = 113 → canonical (s.rip + 18446744073709550880#64) = true)
    (call150 : i.val = 150 → canonical (s.rip + 18446744073709550818#64) = true)
    (call168 : i.val = 168 → canonical (s.rip + 18446744073709550639#64) = true)
    (call204 : i.val = 204 → canonical (s.rip + 18446744073709550475#64) = true)
    (returning : i.val = 230 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alts : (0 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 32) ∨ (32 ≤ i.val ∧ i.val < 48) ∨ (48 ≤ i.val ∧ i.val < 64) ∨ (64 ≤ i.val ∧ i.val < 80) ∨ (80 ≤ i.val ∧ i.val < 96) ∨ (96 ≤ i.val ∧ i.val < 112) ∨ (112 ≤ i.val ∧ i.val < 128) ∨ (128 ≤ i.val ∧ i.val < 144) ∨ (144 ≤ i.val ∧ i.val < 160) ∨ (160 ≤ i.val ∧ i.val < 176) ∨ (176 ≤ i.val ∧ i.val < 192) ∨ (192 ≤ i.val ∧ i.val < 208) ∨ (208 ≤ i.val ∧ i.val < 224) ∨ (224 ≤ i.val ∧ i.val < 231) := by omega
  rcases alts with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact instructionGroup0 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup16 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup32 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup48 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup64 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup80 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup96 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup112 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup128 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup144 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup160 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup176 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup192 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup208 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning
  · exact instructionGroup224 i h.1 h.2 s running call43 call80 call113 call150 call168 call204 returning

end Libp2p.YamuxEmit.X86_64
