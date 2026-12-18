import Proofs.StreamOpenX86_64Step0
import Proofs.StreamOpenX86_64Step16
import Proofs.StreamOpenX86_64Step32
import Proofs.StreamOpenX86_64Step48
import Proofs.StreamOpenX86_64Step64
import Proofs.StreamOpenX86_64Step80
import Proofs.StreamOpenX86_64Step96
import Proofs.StreamOpenX86_64Step112

namespace Libp2p.StreamOpen.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4096 in
theorem instructionEffect (i : Fin 113) (s : Cpu) (running : s.ms = none)
    (call23 : i.val = 23 → canonical (s.rip + 18446744073709473624#64) = true)
    (call45 : i.val = 45 → canonical (s.rip + 18446744073709475127#64) = true)
    (call50 : i.val = 50 → canonical (s.rip + 18446744073709475635#64) = true)
    (call101 : i.val = 101 → canonical (s.rip + 18446744073709550159#64) = true)
    (call106 : i.val = 106 → canonical (s.rip + 18446744073709439834#64) = true)
    (returning : i.val = 112 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 := (by decide +kernel : ∀ i : Fin 113, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112) i
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running (call23 (by decide))
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running
  · exact instructionEffect37 s running
  · exact instructionEffect38 s running
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running
  · exact instructionEffect41 s running
  · exact instructionEffect42 s running
  · exact instructionEffect43 s running
  · exact instructionEffect44 s running
  · exact instructionEffect45 s running (call45 (by decide))
  · exact instructionEffect46 s running
  · exact instructionEffect47 s running
  · exact instructionEffect48 s running
  · exact instructionEffect49 s running
  · exact instructionEffect50 s running (call50 (by decide))
  · exact instructionEffect51 s running
  · exact instructionEffect52 s running
  · exact instructionEffect53 s running
  · exact instructionEffect54 s running
  · exact instructionEffect55 s running
  · exact instructionEffect56 s running
  · exact instructionEffect57 s running
  · exact instructionEffect58 s running
  · exact instructionEffect59 s running
  · exact instructionEffect60 s running
  · exact instructionEffect61 s running
  · exact instructionEffect62 s running
  · exact instructionEffect63 s running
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
  · exact instructionEffect80 s running
  · exact instructionEffect81 s running
  · exact instructionEffect82 s running
  · exact instructionEffect83 s running
  · exact instructionEffect84 s running
  · exact instructionEffect85 s running
  · exact instructionEffect86 s running
  · exact instructionEffect87 s running
  · exact instructionEffect88 s running
  · exact instructionEffect89 s running
  · exact instructionEffect90 s running
  · exact instructionEffect91 s running
  · exact instructionEffect92 s running
  · exact instructionEffect93 s running
  · exact instructionEffect94 s running
  · exact instructionEffect95 s running
  · exact instructionEffect96 s running
  · exact instructionEffect97 s running
  · exact instructionEffect98 s running
  · exact instructionEffect99 s running
  · exact instructionEffect100 s running
  · exact instructionEffect101 s running (call101 (by decide))
  · exact instructionEffect102 s running
  · exact instructionEffect103 s running
  · exact instructionEffect104 s running
  · exact instructionEffect105 s running
  · exact instructionEffect106 s running (call106 (by decide))
  · exact instructionEffect107 s running
  · exact instructionEffect108 s running
  · exact instructionEffect109 s running
  · exact instructionEffect110 s running
  · exact instructionEffect111 s running
  · exact instructionEffect112 s running (returning (by decide))

end Libp2p.StreamOpen.X86_64
