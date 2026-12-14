import Proofs.MsIsARM64Steps

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

open VarintLength.ARM64 (write8_allPerm)

set_option linter.unusedSimpArgs false

theorem stackValid {base : Address} {s : State} (e : Entry base s) :
    (protectedStack s).Valid := by
  have h : (protectedStack s).base.toNat = s.sp.toNat - 80 :=
    BitVec.toNat_sub_of_le (show (80#64 : Address) ≤ s.sp from e.stackLower)
  change (protectedStack s).base.toNat + 80 ≤ 2 ^ 64
  rw [h]
  have := s.sp.isLt
  omega

theorem spanContains {r : Region} {a : Address} (fit : r.Valid) (atByte : Span r.base r.size a) :
    r.Contains a := by
  obtain ⟨i, hi, rfl⟩ := atByte
  change r.base.toNat + r.size ≤ 2 ^ 64 at fit
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat < r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

theorem stackSeparate {base : Address} {s : State} (e : Entry base s) {r : Region}
    (listed : r ∈ [recordRegion s, lengthRegion s, rightRegion s, resultRegion s] ++ codeRegions base)
    (fit : r.Valid) : Disjoint r.base r.size (protectedStack s).base 80 :=
  fun x data stack => e.framePrivate r listed x (spanContains (stackValid e) stack) (spanContains fit data)

theorem outputSeparate {base : Address} {s : State} (e : Entry base s) {r : Region}
    (listed : r ∈ [recordRegion s, lengthRegion s, rightRegion s] ++ codeRegions base)
    (fit : r.Valid) : Disjoint r.base r.size (output s) 8 :=
  fun x data out => e.resultPrivate r listed x (spanContains e.resultValid out) (spanContains fit data)

theorem stackAt (s : State) (i : Nat) (h : 2 ≤ i) :
    stackWord s i = frameEnd s + BitVec.ofNat 64 (8 * i - 16) := by
  unfold stackWord protectedStack frameEnd
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  have add : 8 * i = 16 + (8 * i - 16) := by omega
  rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (16 + (8 * i - 16)) from
    congrArg (BitVec.ofNat 64) add]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

abbrev Write := Address × Address

def writes (s : State) : List Write :=
  [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0),
   (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s),
   (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)]

def writeOne (m : Memory) (w : Write) : Memory := m.write64 w.1 w.2

def written (s : State) (n : Nat) : Memory := ((writes s).take n).foldl writeOne s.mem

theorem writtenPrefix (s : State) : written s 3 = prefixMemory s := rfl
theorem writtenCall (s : State) : written s 9 = callMemory s := rfl

theorem writtenAgree {s : State} {p : Address} {len k : Nat}
    (stack : Disjoint p len (protectedStack s).base 80) (out : Disjoint p len (output s) 8) :
    Agree (written s k) s.mem p len := by
  have safe (w : Write) (member : w ∈ writes s) : Disjoint p len w.1 8 := by
    unfold writes at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact out
      | intro a bytes slot
        exact stack a bytes (subspan (by decide) slot)
  unfold written
  have all (L : List Write) (h : ∀ w ∈ L, w ∈ writes s) (m : Memory) :
      Agree (L.foldl writeOne m) m p len := by
    induction L generalizing m with
    | nil => exact fun _ _ => rfl
    | cons w tail ih =>
      exact (ih (fun w mem => h w (List.mem_cons_of_mem _ mem)) (writeOne m w)).trans
        (Agree.write64 (fun _ _ => rfl) (safe w (h w List.mem_cons_self)))
  exact all _ (fun _ hit => List.mem_of_mem_take hit) _

theorem writtenReadable (s : State) (k : Nat) (p : Address) (n : Nat)
    (h : s.mem.canRead p n = true) : (written s k).canRead p n = true := by
  unfold written
  generalize (writes s).take k = L
  suffices ∀ m : Memory, m.canRead p n = true → (L.foldl writeOne m).canRead p n = true from this _ h
  induction L with
  | nil => exact fun _ grant => grant
  | cons w rest ih =>
    intro m grant
    exact ih _ (write64_canRead m _ p _ n grant)

theorem writtenWrapper {base : Address} {s : State} (e : Entry base s) (k : Nat) :
    ImageLoaded base (written s k) := by
  have member : (⟨base, 80⟩ : Region) ∈ codeRegions base := by simp [codeRegions]
  have fit := e.validCode _ member
  have eq := writtenAgree (k := k) (stackSeparate e (List.mem_append_right _ member) fit)
    (outputSeparate e (List.mem_append_right _ member) fit)
  intro i
  have atSite := eq.subspan (offset := 4 * i.val) (size := 4) (by change 4 * i.val + 4 ≤ 80; have := i.isLt; omega)
  obtain ⟨aligned, exec, bytes⟩ := e.wrapper i
  exact ⟨aligned, atSite.canExec.trans exec, atSite.read32.trans bytes⟩

theorem writtenWritable (s : State) (k : Nat) (p : Address) (n : Nat) :
    (written s k).canWrite p n = s.mem.canWrite p n := by
  unfold written
  generalize (writes s).take k = L
  suffices ∀ m : Memory, (L.foldl writeOne m).canWrite p n = m.canWrite p n from this _
  induction L with
  | nil => intro m; rfl
  | cons w rest ih =>
    intro m
    exact (ih _).trans (by simp only [writeOne, Memory.write64, Memory.canWrite, write8_allPerm])

theorem stackAligned {base : Address} {s : State} (e : Entry base s) :
    s.spAligned = true := by
  exact (MplexHeader.ARM64.sp_alignment s).mpr e.stackAligned

theorem frameAligned {base : Address} {s : State} (e : Entry base s) :
    (frameEnd s).toNat % 16 = 0 := by
  have low : (64#64 : Address) ≤ s.sp := by
    change 64 ≤ s.sp.toNat
    have := e.stackLower
    omega
  change (s.sp - 64#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le low]
  have := e.stackAligned
  change (s.sp.toNat - 64) % 16 = 0
  change 64 ≤ s.sp.toNat at low
  omega

theorem lengthUnchanged {base : Address} {s : State} (e : Entry base s) (k : Nat) :
    (written s k).read64 (length s) = count s := by
  have stack := stackSeparate e (r := lengthRegion s) (by simp) e.countValid
  have out := outputSeparate e (r := lengthRegion s) (by simp) e.countValid
  exact (writtenAgree (k := k) stack out).read64

theorem headerUnchanged {base : Address} {s : State} (e : Entry base s) (k : Nat) :
    (written s k).read64 (record s + 8) = held s ∧
    (written s k).read64 (record s + 16) = header s := by
  have stack := stackSeparate e (r := recordRegion s) (by simp) e.recordValid
  have out := outputSeparate e (r := recordRegion s) (by simp) e.recordValid
  have agree := writtenAgree (k := k) stack out
  exact ⟨(agree.subspan (offset := 8) (size := 8) (by change 8 + 8 ≤ 160; decide)).read64,
    (agree.subspan (offset := 16) (size := 8) (by change 16 + 8 ≤ 160; decide)).read64⟩

end Libp2p.MsIs.ARM64
