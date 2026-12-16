import Proofs.StreamQueueX86_64Copy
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




theorem plusSucc (a : Word) (n : Nat) : a + word (n+1) = a+1+word n := by
  unfold word
  rw [Nat.add_comm,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem copyAll (e : Boundary r b s q) (xs : List Byte) (a d : Word) (fit : xs.length < 2^64)
    (ht : Held s t (copyPC b xs.length) a d (word xs.length))
    (st : Stable (owned s q) s.mem t.mem)
    (src : ∀ i < xs.length, Readable r s q (a+word i))
    (bytes : ∀ i (hi : i < xs.length), s.mem.read (a+word i) = xs[i])
    (dest : ∀ i < xs.length, Writable r s q (d+word i)) :
    ∃ u, Segment r b t (copyTrace (copyStep b) a d xs.length) u ∧
      Held s u (b+131) (a+word xs.length) (d+word xs.length) 0 ∧
      u.mem = emit Mem.write d t.mem xs ∧ Stable (owned s q) s.mem u.mem := by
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


end Libp2p.StreamQueue.X86_64
