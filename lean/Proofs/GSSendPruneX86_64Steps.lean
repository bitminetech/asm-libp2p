import Proofs.GSSendPruneX86_64Count
import Proofs.GSSendPruneX86_64Outer
import Proofs.GSSendPruneX86_64Inner
import Proofs.GSSendPruneX86_64Effects
namespace Libp2p.GSSendPrune.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 94) (s : Cpu) (running : s.ms = none)
    (reserve : i.val = 28 → canonical (s.rip + 5 + 55221) = true)
    (release : i.val = 90 → canonical (s.rip + 5 - 2094) = true)
    (returning : i.val = 93 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site28 s running (reserve rfl)
  · exact site29 s running
  · exact site30 s running
  · exact site31 s running
  · exact site32 s running
  · exact site33 s running
  · exact site34 s running
  · exact site35 s running
  · exact site36 s running
  · exact site37 s running
  · exact site38 s running
  · exact site39 s running
  · exact site40 s running
  · exact site41 s running
  · exact site42 s running
  · exact site43 s running
  · exact site44 s running
  · exact site45 s running
  · exact site46 s running
  · exact site47 s running
  · exact site48 s running
  · exact site49 s running
  · exact site50 s running
  · exact site51 s running
  · exact site52 s running
  · exact site53 s running
  · exact site54 s running
  · exact site55 s running
  · exact site56 s running
  · exact site57 s running
  · exact site58 s running
  · exact site59 s running
  · exact site60 s running
  · exact site61 s running
  · exact site62 s running
  · exact site63 s running
  · exact site64 s running
  · exact site65 s running
  · exact site66 s running
  · exact site67 s running
  · exact site68 s running
  · exact site69 s running
  · exact site70 s running
  · exact site71 s running
  · exact site72 s running
  · exact site73 s running
  · exact site74 s running
  · exact site75 s running
  · exact site76 s running
  · exact site77 s running
  · exact site78 s running
  · exact site79 s running
  · exact site80 s running
  · exact site81 s running
  · exact site82 s running
  · exact site83 s running
  · exact site84 s running
  · exact site85 s running
  · exact site86 s running
  · exact site87 s running
  · exact site88 s running
  · exact site89 s running
  · exact site90 s running (release rfl)
  · exact site91 s running
  · exact site92 s running
  · exact site93 s running (returning rfl)

end Libp2p.GSSendPrune.X86_64
