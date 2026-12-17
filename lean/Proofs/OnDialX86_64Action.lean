import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Small
namespace Libp2p.OnDial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)





theorem publishWord (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m)
    (j : Nat) (fits : j+8 ≤ room q) (v : Word) :
    Stable (Rest s q) (ins s) (write m (cursor (out s) q+word j) v) := by
  have size := (actionBounds e.valid).1
  have ok : q.count+24+j+8 ≤ q.size := by unfold room at fits; omega
  apply h.word
  intro y z
  have eq : cursor (out s) q + word j = out s + word (q.count+24+j) := by
    simp only [cursor,word,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [eq] at z
  exact .inr (.inr (.inr (.inr ( sub _ ok z))))

theorem publishCount (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m) (v : Word) :
    Stable (Rest s q) (ins s) (write m (out s+16) v) := by
  have size := (actionBounds e.valid).1
  apply h.word
  intro y z
  exact .inr (.inr (.inr (.inr (sub 16 (by omega) z))))

theorem rights (e : Boundary r b s q) (j : Nat) (fits : j+8 ≤ room q) :
    r.write (cursor (out s) q+word j) 8 := by
  have size := (actionBounds e.valid).1
  have ok : q.count+24+j+8 ≤ q.size := by unfold room at fits; omega
  have eq : cursor (out s) q + word j = out s + word (q.count+24+j) := by
    simp only [cursor,word,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [eq]
  exact (e.actions _ ok).2

theorem failedSafe (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m)
    (fits : 32 ≤ room q) : Stable (Rest s q) (ins s) (failed write (out s) q m) := by
  have d0 := publishWord e h 0 (by omega) 32
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at d0
  have d1 := publishWord e d0 8 (by omega) 9
  have d2 := publishWord e d1 16 (by omega) q.token
  have d3 := publishWord e d2 24 (by omega) 4
  exact publishCount e d3 _

theorem dialSafe (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m)
    (fits : 56 ≤ room q) : Stable (Rest s q) (ins s) (dial write (out s) q m) := by
  have d0 := publishWord e h 0 (by omega) 56
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at d0
  have d1 := publishWord e d0 8 (by omega) 1
  have d2 := publishWord e d1 16 (by omega) (handle q)
  have d3 := publishWord e d2 24 (by omega) q.addr0
  have d4 := publishWord e d3 32 (by omega) q.addr1
  have d5 := publishWord e d4 40 (by omega) q.addr2
  have d6 := publishWord e d5 48 (by omega) q.addr3
  exact publishCount e d6 _


end Libp2p.OnDial.X86_64
