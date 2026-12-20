import Proofs.PeerScoreX86_64Slots
import Proofs.PeerScoreX86_64Flags
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

theorem Saved.next (e : Boundary rights c s) {j : Nat} (h : Saved c s m j) (hi : j < 6) :
    Saved c s (poke m (c.frame+word (144-8*j)) (savedValue s j)) (j+1) := by
  intro i bound
  by_cases same : i = j
  · subst i
    rw [localRead]
  rw [slotOther e (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact h i (by omega)

structure Pushed (c : Call) (s t : Cpu) (n : Nat) (ip : Word) : Prop where
  live : t.ms = none
  pc : t.rip = ip
  regs : t.regs = { s.regs with rsp := c.frame+word (152-8*n) }
  frame : Same c s t.mem
  saved : Saved c s t.mem n
  keep : kept s t
  csr : t.mxcsr = s.mxcsr

end Libp2p.PeerScore.X86_64
