import Proofs.MplexEmitARM64Loop
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

set_option maxHeartbeats 430000
private theorem countEnd (d : Word) (k : Nat) : d + word (k+1) - 1 = d + word k := by unfold word; bv_omega
private theorem indexSub (d : Word) (k : Nat) : d-1-word k = d-word (k+1) := by unfold word; bv_omega

theorem copyKey (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Stable (rest s q) (spills s) t.mem)
    (so : Stable (targetBytes s q) m t.mem)
    (atLoop : atKey s q c h (if xs.length = 0 then b+372 else b+356) src out xs.length t)
    (hx : ∀ l < xs.length, localBytes s (src+word l))
    (hd : ∀ l < xs.length, targetBytes s q (out+word l))
    (value : ∀ l < xs.length, Memory.read8 t.mem (src+word l) = xs[l]!) :
    ∃ u, Segment b t (walk (fun r v => block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c r v [89, 90, 91, 92]) src out false xs.length) u ∧
      u.mem = Memory.writeBytes t.mem out xs ∧
      Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) m u.mem ∧
      atKey s q c h (b+372) (src+word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.stop _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : localBytes s src := by simpa [word] using hx 0 (by simp)
    have hd0 : targetBytes s q out := by simpa [word] using hd 0 (by simp)
    have v0 : Memory.read8 t.mem src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,next⟩ := oneKey e c h src out xs.length (by omega) x st atLoop
      hx0 hd0 v0
    have dv : Stable (targetBytes s q) t.mem v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable (Stable.refl _ _) hd0 x
    have sv : Stable (rest s q) (spills s) v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable st (outRest s q _ hd0) x
    have ov : Stable (targetBytes s q) m v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable so hd0 x
    have idx (l : Nat) : src+1+word l = src+word (l+1) := by unfold word; bv_omega
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, localBytes s (src+1+word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, targetBytes s q (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, Memory.read8 v.mem (src+1+word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src+1) (out+1) (by omega) sv ov next
      input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w',w]; rfl
    · rw [idx,dstIdx] at last; exact last

theorem copyLen (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Stable (rest s q) (spills s) t.mem)
    (so : Stable (targetBytes s q) m t.mem)
    (atLoop : atLen s q c h (if xs.length = 0 then b+396 else b+380) src out xs.length t)
    (hx : ∀ l < xs.length, localBytes s (src+word l))
    (hd : ∀ l < xs.length, targetBytes s q (out+word l))
    (value : ∀ l < xs.length, Memory.read8 t.mem (src+word l) = xs[l]!) :
    ∃ u, Segment b t (walk (fun r v => block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c r v [95, 96, 97, 98]) src out false xs.length) u ∧
      u.mem = Memory.writeBytes t.mem out xs ∧
      Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) m u.mem ∧
      atLen s q c h (b+396) (src+word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.stop _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : localBytes s src := by simpa [word] using hx 0 (by simp)
    have hd0 : targetBytes s q out := by simpa [word] using hd 0 (by simp)
    have v0 : Memory.read8 t.mem src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,next⟩ := oneLen e c h src out xs.length (by omega) x st atLoop
      hx0 hd0 v0
    have dv : Stable (targetBytes s q) t.mem v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable (Stable.refl _ _) hd0 x
    have sv : Stable (rest s q) (spills s) v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable st (outRest s q _ hd0) x
    have ov : Stable (targetBytes s q) m v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable so hd0 x
    have idx (l : Nat) : src+1+word l = src+word (l+1) := by unfold word; bv_omega
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, localBytes s (src+1+word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, targetBytes s q (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, Memory.read8 v.mem (src+1+word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src+1) (out+1) (by omega) sv ov next
      input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w',w]; rfl
    · rw [idx,dstIdx] at last; exact last

theorem copyName (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Stable (rest s q) (spills s) t.mem)
    (so : Stable (targetBytes s q) m t.mem)
    (atLoop : atName s q c h (if xs.length = 0 then b+448 else b+432) src out xs.length t)
    (hs : frame s+96 + word xs.length - 1 = src)
    (hx : ∀ l < xs.length, localBytes s (src-word l))
    (hd : ∀ l < xs.length, targetBytes s q (out+word l))
    (value : ∀ l < xs.length, Memory.read8 t.mem (src-word l) = xs[l]!) :
    ∃ u, Segment b t (walk (fun r v => block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c r v [108, 109, 110, 111]) src out true xs.length) u ∧
      u.mem = Memory.writeBytes t.mem out xs ∧
      Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) m u.mem ∧
      atName s q c h (b+448) (src-word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.stop _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : localBytes s src := by simpa [word] using hx 0 (by simp)
    have hd0 : targetBytes s q out := by simpa [word] using hd 0 (by simp)
    have v0 : Memory.read8 t.mem src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,next⟩ := oneName e c h src out xs.length (by omega) x st atLoop
      (by rw [← hs,List.length_cons,countEnd]) hx0 hd0 v0
    have dv : Stable (targetBytes s q) t.mem v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable (Stable.refl _ _) hd0 x
    have sv : Stable (rest s q) (spills s) v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable st (outRest s q _ hd0) x
    have ov : Stable (targetBytes s q) m v.mem := by
      rw [w]; exact ChunkTake.ARM64.byteStable so hd0 x
    have idx (l : Nat) : src-1-word l = src-word (l+1) := indexSub _ _
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, localBytes s (src-1-word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, targetBytes s q (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, Memory.read8 v.mem (src-1-word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src-1) (out+1) (by omega) sv ov next
      (by rw [← hs,List.length_cons,countEnd]) input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w',w]; rfl
    · rw [idx,dstIdx] at last; exact last

end Libp2p.MplexEmit.ARM64
