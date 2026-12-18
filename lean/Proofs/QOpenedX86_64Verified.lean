import Proofs.QOpenedX86_64Local
import Proofs.QOpenedX86_64Start
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Inbound
namespace Libp2p.QOpened.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨u,p,d,m,x,y,z⟩ := start e
  have all : Completes r b s q s (route q) := by
    unfold route
    apply code p
    by_cases tag : q.tag = 0
    · rw [if_pos tag] at d ⊢
      exact remoteComplete e tag d m x y
    rw [if_neg tag] at d ⊢
    exact localComplete e tag d m x z
  obtain ⟨v,path,ok⟩ := all
  exact ⟨v,path,ok,correct e.valid⟩

end Libp2p.QOpened.X86_64
