import Proofs.MplexEmitRISCV64Loop
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem countEnd (d : Word) (k : Nat) : d + word (k+1) - 1 = d + word k := by unfold word; bv_omega
private theorem indexSub (d : Word) (k : Nat) : d-1-word k = d-word (k+1) := by unfold word; bv_omega


theorem outByte (e : Boundary c p s) (d : Delta p c.actionMem.Contains m n)
    {x : Word} (hx : c.localMem.Contains x) : (p.view n).byteAt x = (p.view m).byteAt x := by
  apply d.view
  intro y hy eq
  have same := e.injective x y (.inl hx) (.inr (.inr (.inr (.inl hy)))) eq
  exact e.reserved x hx (.inr (.inr (.inl (same.symm ▸ hy))))

theorem bytesSame (eq : m.mem = n.mem) (d : Word) (xs : List (BitVec 8)) :
    (putBytes p m d xs).mem = (putBytes p n d xs).mem := by
  induction xs generalizing m n d with
  | nil => exact eq
  | cons x xs ih =>
    apply ih
    simp only [writeByte,VarintLength.RISCV64.patchByte,eq]

theorem byteAppend (p : Mapping) (m : Machine) (d : Word) (xs ys : List (BitVec 8)) :
    putBytes p m d (xs ++ ys) = putBytes p (putBytes p m d xs) (d+word xs.length) ys := by
  induction xs generalizing d m with
  | nil => simp [putBytes,word]
  | cons x xs ih =>
    simp only [List.cons_append,putBytes,List.length_cons,ih,word,BitVec.ofNat_add,
      BitVec.ofNat_one,BitVec.add_assoc,show (1 : Word) = 1#64 by rfl,BitVec.add_comm (1#64)]

theorem copyKey (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Frame c p s t)
    (so : Delta p c.actionMem.Contains m t)
    (atLoop : atKey c g h (if xs.length = 0 then 105 else 99) src out xs.length t)
    (hx : ∀ l < xs.length, c.localMem.Contains (src+word l))
    (hd : ∀ l < xs.length, c.actionMem.Contains (out+word l))
    (value : ∀ l < xs.length, (p.view t).byteAt (src+word l) = xs[l]!) :
    ∃ u, Segment c.base c.caller t (walk (fun r v => block c.base c.state c.frame c.request c.actions c.receipt c.q g r v [99, 100, 101, 102, 103, 104]) src out false xs.length) u ∧
      u.mem = (putBytes p t out xs).mem ∧
      Frame c p s u ∧ Delta p c.actionMem.Contains m u ∧
      atKey c g h (105) (src+word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.done _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : c.localMem.Contains src := by simpa [word] using hx 0 (by simp)
    have hd0 : c.actionMem.Contains out := by simpa [word] using hd 0 (by simp)
    have v0 : (p.view t).byteAt src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,sv,next⟩ := oneKey e g h src out xs.length (by omega) x st atLoop
      hx0 hd0 v0
    have dv : Delta p c.actionMem.Contains t v :=
      Delta.same (ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) hd0 x) w
    have ov := so.chain dv (fun _ hx => hx)
    have idx (l : Nat) : src+1+word l = src+word (l+1) := by unfold word; bv_omega
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, c.localMem.Contains (src+1+word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, c.actionMem.Contains (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, (p.view v).byteAt (src+1+word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src+1) (out+1) (by omega) sv ov next
      input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w']; exact bytesSame w _ _
    · rw [idx,dstIdx] at last; exact last

theorem copyLen (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Frame c p s t)
    (so : Delta p c.actionMem.Contains m t)
    (atLoop : atLen c g h (if xs.length = 0 then 113 else 107) src out xs.length t)
    (hx : ∀ l < xs.length, c.localMem.Contains (src+word l))
    (hd : ∀ l < xs.length, c.actionMem.Contains (out+word l))
    (value : ∀ l < xs.length, (p.view t).byteAt (src+word l) = xs[l]!) :
    ∃ u, Segment c.base c.caller t (walk (fun r v => block c.base c.state c.frame c.request c.actions c.receipt c.q g r v [107, 108, 109, 110, 111, 112]) src out false xs.length) u ∧
      u.mem = (putBytes p t out xs).mem ∧
      Frame c p s u ∧ Delta p c.actionMem.Contains m u ∧
      atLen c g h (113) (src+word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.done _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : c.localMem.Contains src := by simpa [word] using hx 0 (by simp)
    have hd0 : c.actionMem.Contains out := by simpa [word] using hd 0 (by simp)
    have v0 : (p.view t).byteAt src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,sv,next⟩ := oneLen e g h src out xs.length (by omega) x st atLoop
      hx0 hd0 v0
    have dv : Delta p c.actionMem.Contains t v :=
      Delta.same (ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) hd0 x) w
    have ov := so.chain dv (fun _ hx => hx)
    have idx (l : Nat) : src+1+word l = src+word (l+1) := by unfold word; bv_omega
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, c.localMem.Contains (src+1+word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, c.actionMem.Contains (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, (p.view v).byteAt (src+1+word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src+1) (out+1) (by omega) sv ov next
      input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w']; exact bytesSame w _ _
    · rw [idx,dstIdx] at last; exact last

theorem copyName (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (xs : List (BitVec 8)) (bound : xs.length ≤ 20)
    (st : Frame c p s t)
    (so : Delta p c.actionMem.Contains m t)
    (atLoop : atName c g h (if xs.length = 0 then 128 else 122) src out xs.length t)
    (hs : c.frame+112 + word xs.length - 1 = src)
    (hx : ∀ l < xs.length, c.localMem.Contains (src-word l))
    (hd : ∀ l < xs.length, c.actionMem.Contains (out+word l))
    (value : ∀ l < xs.length, (p.view t).byteAt (src-word l) = xs[l]!) :
    ∃ u, Segment c.base c.caller t (walk (fun r v => block c.base c.state c.frame c.request c.actions c.receipt c.q g r v [122, 123, 124, 125, 126, 127]) src out true xs.length) u ∧
      u.mem = (putBytes p t out xs).mem ∧
      Frame c p s u ∧ Delta p c.actionMem.Contains m u ∧
      atName c g h (128) (src-word xs.length) (out+word xs.length) 0 u := by
  induction xs generalizing src out t with
  | nil =>
    refine ⟨t,.done _,rfl,st,so,?_⟩
    simpa [word] using atLoop
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have hx0 : c.localMem.Contains src := by simpa [word] using hx 0 (by simp)
    have hd0 : c.actionMem.Contains out := by simpa [word] using hd 0 (by simp)
    have v0 : (p.view t).byteAt src = x := by simpa [word] using value 0 (by simp)
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at atLoop
    obtain ⟨v,first,w,sv,next⟩ := oneName e g h src out xs.length (by omega) x st atLoop
      (by rw [← hs,List.length_cons,countEnd]) hx0 hd0 v0
    have dv : Delta p c.actionMem.Contains t v :=
      Delta.same (ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) hd0 x) w
    have ov := so.chain dv (fun _ hx => hx)
    have idx (l : Nat) : src-1-word l = src-word (l+1) := indexSub _ _
    have dstIdx (l : Nat) : out+1+word l = out+word (l+1) := by unfold word; bv_omega
    have input : ∀ l < xs.length, c.localMem.Contains (src-1-word l) := by
      intro l lt; rw [idx]; exact hx _ (by simpa using lt)
    have output : ∀ l < xs.length, c.actionMem.Contains (out+1+word l) := by
      intro l lt; rw [dstIdx]; exact hd _ (by simpa using lt)
    have dataOk : ∀ l < xs.length, (p.view v).byteAt (src-1-word l) = xs[l]! := by
      intro l lt
      rw [outByte e dv (input l lt),idx]
      simpa using value (l+1) (by simpa using lt)
    obtain ⟨u,tail,w',su,ou,last⟩ := ih (t:=v) (src-1) (out+1) (by omega) sv ov next
      (by rw [← hs,List.length_cons,countEnd]) input output dataOk
    simp only [List.length_cons,walk,if_true,if_false,Bool.false_eq_true]
    refine ⟨u,first.append tail,?_,su,ou,?_⟩
    · rw [w']; exact bytesSame w _ _
    · rw [idx,dstIdx] at last; exact last


end Libp2p.MplexEmit.RISCV64
