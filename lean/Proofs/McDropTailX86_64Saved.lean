import Proofs.McDropTailX86_64Del
namespace Libp2p.McDropTail.X86_64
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
  apply keep (wordStable (self (Byte (a+word j) 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at same
  omega


theorem stableHeap (p : Word) (q : Request) (m : Mem) :
    Stable (HeapByte p q) m (HeapFree.expected writeWord p q.heap m) := by
  unfold HeapFree.expected HeapFree.applyEdits
  generalize eq : HeapFree.reference q.heap = xs
  have cover : ∀ x ∈ xs, x ∈ HeapFree.reference q.heap := by rw [eq]; simp
  clear eq
  suffices aux : ∀ n, Stable (HeapByte p q) m n →
      Stable (HeapByte p q) m (xs.foldl (fun s x => writeWord s (p+word x.1) x.2) n) from aux m (self _ _)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n h
    apply ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    exact wordStable h (fun a ha => ⟨x,cover x (by simp),ha⟩)

theorem stackKeep (e : Boundary r b s q) {i : Nat} (hi : i+8 ≤ 64) :
    (postFree b s q).readSize .q (slot s + word i) =
      (spill b s s.mem).readSize .q (slot s + word i) := by
  apply keep (stableHeap _ _ _)
  intro j hj hit
  have inside : localBytes s (slot s+word i+word j) :=
    ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact (e.stackApart _ inside).1 (.inl hit)

theorem beforeReturn (m : Mem) (a v : Word) (i : Nat) (lo : 8 ≤ i) (hi : i ≤ 56) :
    (m.writeSize .q a v).readSize .q (a+word i) = m.readSize .q (a+word i) := by
  apply keep (wordStable (self (Byte a 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  have same := congrArg BitVec.toNat eq
  simp [word,BitVec.toNat_add] at same
  omega

theorem stackWords (e : Boundary r b s q) :
    (postFree b s q).readSize .q (frame s+32) = ptr s ∧
    (postFree b s q).readSize .q (frame s+40) = arg s := by
  have x : frame s+32 = slot s+word 40 := by simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have y : frame s+40 = slot s+word 48 := by simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [x,y,stackKeep e (i:=40) (by decide),stackKeep e (i:=48) (by decide),spill,x,y,
    beforeReturn _ _ _ 40 (by decide) (by decide),beforeReturn _ _ _ 48 (by decide) (by decide),
    readApart _ _ 40 48 (by decide) (by decide),readStored,readStored]
  exact ⟨rfl,rfl⟩

end Libp2p.McDropTail.X86_64
