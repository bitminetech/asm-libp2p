import Proofs.HeapFreeX86_64Memory

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}

def detachOnly (b p : Val) (q : Request) (k : Block) : List Observation :=
  [⟨b+97,3,none,none⟩,⟨b+100,4,none,some (p+word (q.start+k.buddy),8)⟩,⟨b+104,5,some (p+word (q.start+k.buddy+8),8),none⟩,
   ⟨b+109,5,some (p+word (q.start+k.buddy+16),8),none⟩,⟨b+114,4,none,none⟩,⟨b+118,2,none,none⟩] ++
  (match q.prev k.buddy with
   | none => [⟨b+127,3,none,some (p+word (head k.order),8)⟩]
   | some x => [⟨b+120,5,none,some (p+word (q.start+x+8),8)⟩,⟨b+125,2,none,none⟩]) ++
  [⟨b+130,4,none,none⟩,⟨b+134,2,none,none⟩] ++
  (match q.next k.buddy with
   | none => []
   | some y => [⟨b+136,5,none,some (p+word (q.start+y+16),8)⟩])

def promote (b : Val) : List Observation :=
  [⟨b+141,3,none,none⟩,⟨b+144,4,none,none⟩,⟨b+148,3,none,none⟩,
   ⟨b+151,4,none,none⟩,⟨b+155,4,none,none⟩,⟨b+159,2,none,none⟩]


theorem backwards (t : Cpu) (b : Val) (hp : t.rip = b + 159#64) (can : canonical (b+77#64) = true) :
    effect 39 t = t.setRip (b+77#64) := by
  have go (delta : Val) (d : 161#64 + delta = 77#64) : effectWith delta 39 t = t.setRip (b+77#64) := by
    change t.setRipChecked (t.rip + 2#64 + delta) = _
    rw [hp,BitVec.add_assoc b 159#64,BitVec.add_assoc]
    change t.setRipChecked (b + (161#64 + delta)) = _
    rw [d]
    simp only [Cpu.setRipChecked,can,if_true,Cpu.setRip]
  exact go (-84) (by decide +kernel)

end Libp2p.HeapFree.X86_64
