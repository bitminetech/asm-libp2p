import Proofs.ShellFlushX86_64MacOSWrite
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent
variable {count : Nat}

theorem far {a p : Word} {i j : Nat} (hi : i+8 ≤ 2^64) (hj : j+8 ≤ 2^64)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Region (p+word i) 8 a) : ¬Region (p+word j) 8 a := by
  obtain ⟨x,hx,rfl⟩ := h
  rintro ⟨y,hy,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


theorem Header.recordWord (e : Boundary r τ b s q l) (h : Header s q l m count)
    (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) (pos : i = 16 ∨ 24 ≤ i)
    {next : Nat} (write : i = 16 → v = word next) (keep : i ≠ 16 → next = count) :
    Header s q l (store m (events s+word i) v) next := by
  let p := events s+word i
  have size := e.valid.sizeFits
  have change : Stable (Region p 8) m (store m p v) := by
    unfold store
    exact (reflStable (Region p 8) m).word (v:=v) (fun _ a => a)
  have c (j : Nat) (hi' : j+8 ≤ 16) :
      (store m p v).readSize .q (context s+word j) = m.readSize .q (context s+word j) :=
    fixed change (fun _ hit a =>
      e.distinct _ (slice (by omega : j+8 ≤ 32+used s) hit) (slice hi a))
  have a (j : Nat) (hi' : j+8 ≤ i) :
      (store m p v).readSize .q (events s+word j) = m.readSize .q (events s+word j) :=
    fixed change (fun _ hit => far (by omega : j+8 ≤ 2^64) (by omega : i+8 ≤ 2^64) (.inl hi') hit)
  have h0 := c 0 (by decide)
  have e0 := a 0 (by omega)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at h0 e0
  refine ⟨e0.trans h.extent,(a 8 (by omega)).trans h.offset,?_,
    h0.trans h.socket,(c 8 (by decide)).trans h.handle⟩
  by_cases eq : i = 16
  · subst i
    exact (readStored m _ v).trans (write rfl)
  · rw [keep eq]
    exact (a 16 (by omega)).trans h.countWord

theorem Header.append (e : Boundary r τ b s q l) {a : Request} (h : Header s q l m a.count)
    (valid : Valid a) (fits : Fits a) (extent : a.extent = q.extent) :
    Header s q l (appendRecord store (events s) a m) (a.count+32) := by
  have low : 24 ≤ a.cursor := by unfold Request.cursor;have := valid.header;omega
  have hi : a.cursor+32 ≤ q.extent := by unfold Fits Request.room Request.length at fits;omega
  have w0 := Header.recordWord e h 16 (by omega) (word (newCount a))
    (.inl rfl) (next := a.count+32) (by simp [newCount,fits,Request.length]) (fun bad => (bad rfl).elim)
  have w1 := Header.recordWord e w0 (a.cursor+0) (by omega) (record a 0)
    (.inr (by omega)) (next := a.count+32) (by intro;omega) (fun _ => rfl)
  have w2 := Header.recordWord e w1 (a.cursor+8) (by omega) (record a 1)
    (.inr (by omega)) (next := a.count+32) (by intro;omega) (fun _ => rfl)
  have w3 := Header.recordWord e w2 (a.cursor+16) (by omega) (record a 2)
    (.inr (by omega)) (next := a.count+32) (by intro;omega) (fun _ => rfl)
  have w4 := Header.recordWord e w3 (a.cursor+24) (by omega) (record a 3)
    (.inr (by omega)) (next := a.count+32) (by intro;omega) (fun _ => rfl)

  simp only [appendRecord,if_pos fits,dest]
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_eq_ofNat,Nat.add_zero] using w4

end Libp2p.ShellFlush.X86_64.MacOS
