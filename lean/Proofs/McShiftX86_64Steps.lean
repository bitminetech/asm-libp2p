import Proofs.McShiftX86_64Count
import Proofs.McShiftX86_64Outer
import Proofs.McShiftX86_64Inner
import Proofs.McShiftX86_64Effects
namespace Libp2p.McShift.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 35) (s : Cpu) (running : s.ms = none)
    (reserve : i.val = 30 → canonical (s.rip + 5 + (-48525)) = true)
    (returning : i.val = 34 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site0 s running
  · exact site1 s running
  · exact site2 s running
  · exact site3 s running
  · exact site4 s running
  · exact site5 s running
  · exact site6 s running
  · exact site7 s running
  · exact site8 s running
  · exact site9 s running
  · exact site10 s running
  · exact site11 s running
  · exact site12 s running
  · exact site13 s running
  · exact site14 s running
  · exact site15 s running
  · exact site16 s running
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running
  · exact site24 s running
  · exact site25 s running
  · exact site26 s running
  · exact site27 s running
  · exact site28 s running
  · exact site29 s running
  · exact site30 s running (reserve rfl)
  · exact site31 s running
  · exact site32 s running
  · exact site33 s running
  · exact site34 s running (returning rfl)

end Libp2p.McShift.X86_64
