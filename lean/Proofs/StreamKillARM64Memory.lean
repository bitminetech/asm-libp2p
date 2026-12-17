import Proofs.StreamResetARM64Equal
import Proofs.StreamKillARM64Segments
import Proofs.StreamKillReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.StreamKill.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 16)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem paired (s : State) : Stable (localBytes s) s.mem (pair s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)

theorem stored (s : State) (q : Request) : Stable (owned s q) s.mem (pair s) :=
  StreamReset.ARM64.widen (paired s) (fun _ h => .inl h)

theorem savedFields (e : CallBoundary b s q) :
    ((pair s).canRead (arg s) 8 = true ∧ (pair s).read64 (arg s) = slot q) ∧
    ((pair s).canRead (ptr s+slot q+24) 8 = true ∧ (pair s).read64 (ptr s+slot q+24) = flags q) ∧
    ((pair s).canRead (ptr s+slot q+32) 8 = true ∧ (pair s).read64 (ptr s+slot q+32) = q.kind) ∧
    ((pair s).canRead (actions s) 8 = true ∧ (pair s).read64 (actions s) = extent q) ∧
    ((pair s).canRead (actions s+8) 8 = true ∧ (pair s).read64 (actions s+8) = offset q) ∧
    ((pair s).canRead (actions s+16) 8 = true ∧ (pair s).read64 (actions s+16) = count q) ∧
    ((pair s).canRead (arg s+160) 8 = true ∧ (pair s).read64 (arg s+160) = q.handle) ∧
    ((pair s).canRead (ptr s+slot q+352) 8 = true ∧ (pair s).read64 (ptr s+slot q+352) = q.target) ∧
    ((pair s).canRead (ptr s+slot q+48) 8 = true ∧ (pair s).read64 (ptr s+slot q+48) = q.failure.tag) ∧
    ((pair s).canRead (arg s+168) 8 = true ∧ (pair s).read64 (arg s+168) = q.failure.reason) := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,_⟩ := e.fields
  have st := paired s
  refine ⟨⟨st.2.1 _ _ e.slotR,(st.read64 ?_).trans f0⟩,
    ⟨st.2.1 _ _ e.flagsR,(st.read64 ?_).trans f3⟩,
    ⟨st.2.1 _ _ e.kindR,(st.read64 ?_).trans f4⟩,
    ⟨st.2.1 _ _ e.sizeR,(st.read64 ?_).trans f7⟩,
    ⟨st.2.1 _ _ e.offsetR,(st.read64 ?_).trans f8⟩,
    ⟨st.2.1 _ _ e.countR,(st.read64 ?_).trans f9⟩,
    ⟨st.2.1 _ _ e.handleR,(st.read64 ?_).trans f1⟩,
    ⟨st.2.1 _ _ e.targetR,(st.read64 ?_).trans f5⟩,
    ⟨st.2.1 _ _ e.tagR,(st.read64 ?_).trans f6⟩,
    ⟨st.2.1 _ _ e.reasonR,(st.read64 ?_).trans f2⟩⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inl rfl) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inl rfl)))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inl rfl))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inl rfl)) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) ⟨⟨i,hi⟩,rfl⟩
  · exact fun i hi h => e.fieldApart _ h _ (.inr (.inr (.inl rfl))) ⟨⟨i,hi⟩,rfl⟩

theorem actionRange (s : State) {a : Word} {k : Nat} (h : k + 8 ≤ q.failure.extent)
    (ha : Contains (actions s + word k) 8 a) : owned s q a :=
  .inr (.inl (subrange k h ha))

theorem cursorRange (e : CallBoundary b s q) {a : Word} {k : Nat} (h : ¬room q < word (k+8)) (small : k ≤ 24)
    (ha : Contains (actions s + cursor q + word k) 8 a) : owned s q a := by
  have inside : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
  rw [BitVec.lt_def,roomValue e.valid,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  apply actionRange s (k:=q.failure.offset + q.failure.count + k) (by omega)
  simpa only [cursor,offset,count,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

theorem resetWrites (e : CallBoundary b s q) (fit : ¬room q < 24) :
    ((pair s)).canWrite (actions s+16) 8 = true ∧
    HasImage b (Memory.write64 (pair s) (actions s+16) (count q+24)) ∧
    ((Memory.write64 (pair s) (actions s+16) (count q+24))).canWrite (actions s+cursor q) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24)) ∧
    ((Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24))).canWrite (actions s+cursor q+8) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) ∧
    ((Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15))).canWrite (actions s+cursor q+16) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) (actions s+cursor q+16) (q.handle)) ∧
    Stable (owned s q) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+16) (count q+24)) (actions s+cursor q) (24)) (actions s+cursor q+8) (15)) (actions s+cursor q+16) (q.handle)) := by
  have st0 := stored s q
  have h : ¬room q < 24 := by bv_omega
  have bound : 24 ≤ q.failure.extent := by
    have lo : 24 ≤ q.failure.offset := e.valid.actions.header
    have hi : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
    omega
  have st1 := st0.word (p:=(actions s+16)) (v:=(count q+24)) (fun _ h0 => actionRange s (k:=16) bound h0)
  have st2 := st1.word (p:=(actions s+cursor q)) (v:=(24)) (fun _ h0 => cursorRange (k:=0) e (by bv_omega) (by decide) (by simpa [word] using h0))
  have st3 := st2.word (p:=(actions s+cursor q+8)) (v:=(15)) (fun _ h0 => cursorRange (k:=8) e (by bv_omega) (by decide) h0)
  have st4 := st3.word (p:=(actions s+cursor q+16)) (v:=(q.handle)) (fun _ h0 => cursorRange (k:=16) e (by bv_omega) (by decide) h0)
  exact ⟨(st0.2.2.1 _ _).trans (e.countW h),
    loaded e st1,
    (st1.2.2.1 _ _).trans (e.sizeW h),
    loaded e st2,
    (st2.2.2.1 _ _).trans (e.kindW h),
    loaded e st3,
    (st3.2.2.1 _ _).trans (e.valueW h),
    loaded e st4,
    st4⟩

theorem failedWrites (e : CallBoundary b s q) (fit : ¬room q < 32) :
    ((pair s)).canWrite (actions s+cursor q+24) 8 = true ∧
    HasImage b (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) ∧
    ((Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason))).canWrite (actions s+16) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) ∧
    ((Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32))).canWrite (actions s+cursor q) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) ∧
    ((Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32))).canWrite (actions s+cursor q+8) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) ∧
    ((Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12))).canWrite (actions s+cursor q+16) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) (actions s+cursor q+16) (q.failure.tag)) ∧
    Stable (owned s q) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (actions s+cursor q+24) (q.failure.reason)) (actions s+16) (count q+32)) (actions s+cursor q) (32)) (actions s+cursor q+8) (12)) (actions s+cursor q+16) (q.failure.tag)) := by
  have st0 := stored s q
  have h : ¬room q < 24 := by bv_omega
  have bound : 24 ≤ q.failure.extent := by
    have lo : 24 ≤ q.failure.offset := e.valid.actions.header
    have hi : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
    omega
  have h32 : ¬room q < 32 := fit
  have st1 := st0.word (p:=(actions s+cursor q+24)) (v:=(q.failure.reason)) (fun _ h0 => cursorRange (k:=24) e h32 (by decide) h0)
  have st2 := st1.word (p:=(actions s+16)) (v:=(count q+32)) (fun _ h0 => actionRange s (k:=16) bound h0)
  have st3 := st2.word (p:=(actions s+cursor q)) (v:=(32)) (fun _ h0 => cursorRange (k:=0) e (by bv_omega) (by decide) (by simpa [word] using h0))
  have st4 := st3.word (p:=(actions s+cursor q+8)) (v:=(12)) (fun _ h0 => cursorRange (k:=8) e (by bv_omega) (by decide) h0)
  have st5 := st4.word (p:=(actions s+cursor q+16)) (v:=(q.failure.tag)) (fun _ h0 => cursorRange (k:=16) e (by bv_omega) (by decide) h0)
  exact ⟨(st0.2.2.1 _ _).trans (e.reasonW h32),
    loaded e st1,
    (st1.2.2.1 _ _).trans (e.countW h),
    loaded e st2,
    (st2.2.2.1 _ _).trans (e.sizeW h),
    loaded e st3,
    (st3.2.2.1 _ _).trans (e.kindW h),
    loaded e st4,
    (st4.2.2.1 _ _).trans (e.valueW h),
    loaded e st5,
    st5⟩

end Libp2p.StreamKill.ARM64
