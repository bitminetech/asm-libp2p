import Proofs.StreamQueueX86_64Alloc
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem readApart (m : Mem) (a : Word) (i j : Nat) (diff : i+8 ≤ j) (bound : j ≤ 64)
    (v : Word) :
    (m.writeSize .q (a+word j) v).readSize .q (a+word i) = m.readSize .q (a+word i) := by
  apply keep (wordStable (self (Bytes (a+word j) 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at same
  omega


theorem stackKeep (e : Boundary r b s q) {i : Nat} (hi : i+8 ≤ 64) :
    (postAlloc b s q).readSize .q (slot s + word i) =
      (spill b s s.mem).readSize .q (slot s + word i) := by
  apply keep (allocated e.valid b s |>.1)
  intro j hj hit
  have inside : localBytes s (slot s+word i+word j) :=
    ⟨i + j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact (e.stackApart _ inside) (.inl hit)

theorem beforeReturn (m : Mem) (a v : Word) (i : Nat) (lo : 8 ≤ i) (hi : i ≤ 56) :
    (m.writeSize .q a v).readSize .q (a+word i) = m.readSize .q (a+word i) := by
  apply keep (wordStable (self (Bytes a 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  have same := congrArg BitVec.toNat eq
  simp [word,BitVec.toNat_add] at same
  omega

theorem stackWords (e : Boundary r b s q) :
    (postAlloc b s q).readSize .q (frame s+32) = ptr s ∧
    (postAlloc b s q).readSize .q (frame s+40) = arg s ∧
    (postAlloc b s q).readSize .q (frame s+48) = src s := by
  have x : frame s+32 = slot s+word 40 := by simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have y : frame s+40 = slot s+word 48 := by simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have z : frame s+48 = slot s+word 56 := by simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [x,y,z,stackKeep e (i:=40) (by decide),stackKeep e (i:=48) (by decide),stackKeep e (i:=56) (by decide),
    spill,triple,pair,x,y,z,beforeReturn _ _ _ 40 (by decide) (by decide),
    beforeReturn _ _ _ 48 (by decide) (by decide),beforeReturn _ _ _ 56 (by decide) (by decide),
    readApart _ _ 40 56 (by decide) (by decide),readApart _ _ 48 56 (by decide) (by decide),
    readApart _ _ 40 48 (by decide) (by decide),readStored,readStored,readStored]
  exact ⟨rfl,rfl,rfl⟩

end Libp2p.StreamQueue.X86_64
