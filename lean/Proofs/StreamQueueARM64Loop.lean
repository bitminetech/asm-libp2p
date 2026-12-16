import Proofs.StreamQueueARM64Copy
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem plusSucc (a : Word) (n : Nat) : a + word (n+1) = a+1+word n := by
  unfold word
  rw [Nat.add_comm,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem copyAll (e : CallBoundary b s q) (xs : List Byte) (a d : Word) (fit : xs.length < 2^64)
    (ht : Held s t (copyPC b xs.length) a d (word xs.length))
    (st : Stable (owned s q) s.mem t.mem)
    (src : ∀ i < xs.length, Readable s q (a+word i))
    (bytes : ∀ i (hi : i < xs.length), s.mem.read8 (a+word i) = xs[i])
    (dest : ∀ i < xs.length, Writable s q (d+word i)) :
    ∃ u, Segment b t (copyTrace (copyStep b) a d xs.length) u ∧
      Held s u (b+132) (a+word xs.length) (d+word xs.length) 0 ∧
      u.mem = emit Memory.write8 d t.mem xs ∧ Stable (owned s q) s.mem u.mem := by
  induction xs generalizing t a d with
  | nil =>
    simp only [List.length_nil,copyTrace,emit,word,BitVec.add_zero] at ht ⊢
    exact ⟨t,.stop _,ht,rfl,st⟩
  | cons x xs ih =>
    rw [List.length_cons] at ht fit src dest ⊢
    rw [copyPC,if_neg (by omega)] at ht
    obtain ⟨u,path,hu,mem,su⟩ := copyOne (x:=x) e ht st
      (by simpa [word] using dest 0 (by omega)) fit
      (by simpa [word] using src 0 (by omega)) (by simpa [word] using bytes 0 (by simp))
    obtain ⟨z,steps,hz,final,sz⟩ := ih (a+1) (d+1) (by omega) hu su
      (fun i hi => by rw [←plusSucc]; exact src (i+1) (by omega))
      (fun i hi => by rw [←plusSucc]; exact bytes (i+1) (by simpa using hi))
      (fun i hi => by rw [←plusSucc]; exact dest (i+1) (by omega))
    rw [copyTrace,plusSucc,plusSucc,emit]
    rw [mem] at final
    exact ⟨z,path.append steps,hz,final,sz⟩

theorem copyPreserves (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : State) :
    Stable (Writes (ptr s) (arg s) q) (spill s (saved s))
      (emit Memory.write8 (dst (ptr s) q) (linked b s q) q.bytes) := by
  have st : Stable (Writes (ptr s) (arg s) q) (spill s (saved s)) (linked b s q) := by
    unfold linked enqueue
    apply wordStable
    · apply wordStable
      · exact wordStable (weaken (allocated v b s).1 (fun _ h => .inl h))
          (fun _ x => .inr ⟨nz,.inl x⟩)
      · exact fun _ x => .inr ⟨nz,.inr (.inl x)⟩
    · exact fun _ x => .inr ⟨nz,.inr (.inr (.inl x))⟩
  suffices ∀ (xs : List Byte) d m, Stable (Writes (ptr s) (arg s) q) (spill s (saved s)) m →
      (∀ i < xs.length, Writes (ptr s) (arg s) q (d+word i)) →
      Stable (Writes (ptr s) (arg s) q) (spill s (saved s)) (emit Memory.write8 d m xs) from
    this _ _ _ st (fun i hi => .inr ⟨nz,.inr (.inr (.inr ⟨i,hi,rfl⟩))⟩)
  intro xs
  induction xs with
  | nil => exact fun _ _ h _ => h
  | cons x xs ih =>
    intro d m h cover
    apply ih (d+1) _ (byteStable h (by simpa [word] using cover 0 (by simp)) x)
    intro i hi; rw [← plusSucc]; exact cover _ (by simpa using hi)

end Libp2p.StreamQueue.ARM64
