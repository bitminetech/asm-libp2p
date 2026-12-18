import Proofs.MplexEmitName
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Wire
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem sendName (e : Boundary r b s q initial) (c : Cursor)
    (fit : (c.pos q).toNat+48 ≤ span q)
    (st : Stable (rest s q) (spills s) t.mem) (so : Stable (targetBytes s q) m t.mem)
    (names : ∀ i < (digits q.id 20).length,
      Mem.read m (frame s+32+word i) = (digits q.id 20)[i]!)
    (here : atName s q c (openHeader q) (b+502) (frame s+32+word (name q).length-1) ((buffers s).pos q c+Header.size q (openHeader q)) (name q).length t) :
    ∃ u, Segment r b t (nameTrace (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c) (frame s) ((buffers s).pos q c) q) u ∧
      u.mem = YamuxHeader.X86_64.writeBytes t.mem ((buffers s).pos q c+Header.size q (openHeader q)) (name q) ∧ Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) m u.mem ∧
      atName s q c (openHeader q) (b+522) (frame s+32+word (name q).length-1-word (name q).length) ((buffers s).pos q c+Header.size q (openHeader q)+word (name q).length) 0 u := by
  obtain ⟨pos,bound⟩ := nameRange q
  have size := openSize q
  have exactLen : (word (name q).length).toNat = (name q).length := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hx : ∀ j < (name q).length, localBytes s (frame s+32+word (name q).length-1-word j) := by
    intro j hj
    obtain ⟨i,hi,eq,_⟩ := nameIndex q (frame s+32) hj
    rw [eq]
    simp only [name,List.length_reverse] at bound
    exact ⟨32+ i,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have hd : ∀ j < (name q).length, targetBytes s q ((buffers s).pos q c+Header.size q (openHeader q)+word j) := by
    intro j hj
    exact ⟨(c.pos q).toNat+(Header.size q (openHeader q)).toNat+j,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  apply copyName e c (openHeader q) _ _ (name q) bound st so (by rw [if_neg (by omega)]; exact here) rfl hx hd
  intro j hj
  obtain ⟨i,hi,eq,val⟩ := nameIndex q (frame s+32) hj
  rw [outByte e so (hx j hj),eq,val]
  exact names i hi

end Libp2p.MplexEmit.X86_64
