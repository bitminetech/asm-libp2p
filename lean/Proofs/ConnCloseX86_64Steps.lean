import Proofs.ConnCloseX86_64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnClose.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 37) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [11, 12, 26, 33] → canonical (destination i.val s) = true)
    (returning : i.val = 36 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have bound : i.val < 37 := i.isLt
  exact instructionEffect0 i s running reserve returning (by omega)


end Libp2p.ConnClose.X86_64
