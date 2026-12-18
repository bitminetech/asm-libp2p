import Proofs.OnOpenStreamAllocation
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Memory
namespace Libp2p.OnOpenStream.X86_64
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


theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem keepChain (h : Kept s t) (g : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

theorem linkRest (h : Stable (Rest s q) (spilled s) m) (v : Val) :
    Stable (Rest s q) (spilled s) (write m (link s) v) :=
  wrote h (fun _ g => .inr (.inl g))


theorem packet (st : Stable (Rest s q) (spilled s) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 96) :
    Stable (Rest s q) (spilled s) (write m (frame s+word (56+j)) v) := by
  apply wrote st
  intro x h
  apply Or.inl
  rw [show frame s+word (56+j) = frame s+56+word j by simp [word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  exact sub j hj h


theorem savedSafe (s : Cpu) (q : Request) : Stable (Rest s q) (spilled s) (saved s) :=
  packet (self _ _) 6 0 (by decide)

end Libp2p.OnOpenStream.X86_64
