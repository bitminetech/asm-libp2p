import Proofs.ConnOutX86_64Restore
import Proofs.ConnOutX86_64Loop

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

def lead (b : Val) (s : Cpu) (q : Request) : List Observation :=
  branchTrace b ++ (if fits q then prepare b s ++
    copying b (frame s+24) (dest s.regs.rdi q) 0 q.message.total else [])

theorem commit (e : Boundary r b s q) (a : Resume b s t q) :
    ∃ u, Segment r b t (lead b s q) u ∧ Done b s u q := by
  unfold lead
  by_cases f : fits q
  · rw [if_pos f,← List.append_assoc]
    obtain ⟨u,head,c,mem⟩ := setup e a f
    obtain ⟨v,body,d,pc,x,m⟩ := copy e f 0 _ (Nat.zero_add _) c
    refine ⟨v,head.append body,⟨d,pc,?_,x⟩⟩
    rw [m,mem,expected,reference,reserved e.valid f,(size e.valid).1]
    rfl
  rw [if_neg f,List.append_nil]
  exact skip e a f


end Libp2p.ConnOut.X86_64
