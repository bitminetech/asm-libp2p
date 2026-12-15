import Proofs.PeerEvictX86_64Segments
import Proofs.SeenFindTransport
import Proofs.PeerEvictReference
import Proofs.IdxFindX86_64Equal

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open SeenFind (AtByte subrange)
open PeerRelease.X86_64 (Rights)
open IdxFind.X86_64 (patchOutside)
open VarintPut.X86_64 (Region)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem asRegion {p a : Val} {n : Nat} : AtByte p n a ↔ Region p n a := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨i.val,i.isLt,h⟩
  · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩

def Stable (P : Val → Prop) (m n : Mem) : Prop :=
  ∀ a, ¬P a → n.read a = m.read a

variable {P : Val → Prop} {m n : Mem}
theorem Stable.word (h : Stable P m n) {p v : Val} (fits : ∀ a, Region p 8 a → P a) :
    Stable P m (n.writeSize .q p v) := by
  intro a ha
  exact (patchOutside _ _ _ _ (fun z => ha (fits a z))).trans (h a ha)

theorem Stable.read (h : Stable P m n) {p : Val} (d : ∀ a, Region p 8 a → ¬P a) :
    n.readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  exact fun i hi => h _ (d _ ⟨i,hi,rfl⟩)

variable {r : Rights} {b : Val} {s : Cpu} {q : Request}

theorem markStable (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (marked s q) := by
  have start : Stable (localBytes s) s.mem s.mem := fun _ _ => rfl
  exact start.word fun _ x => .inr x

theorem spillStable (b : Val) (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (spills b s q) := by
  apply (markStable s q).word
  exact fun _ ⟨j,hj,eq⟩ => .inl ⟨j,by omega,eq⟩

theorem loaded (e : Boundary r b s q) (h : Stable (localBytes s) s.mem n) : ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem readStored (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v :=
  readSize_writeSize_q _ _ _

end Libp2p.PeerEvict.X86_64
