import Proofs.ShellFlushRISCV64Move
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open VarintLength.RISCV64 (patchByte)
open MplexHeader.RISCV64 (mapped_equal)
open ShellLayout.RISCV64 (patchWord_outside)

theorem sameStore {P : Word → Prop} (p : Placement) (h : Same P t u) (a x : Word) :
    Same P (store p t a x) (store p u a x) := by
  intro y away
  have range : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [store,patchWord,range,List.foldl_cons,List.foldl_nil,patchByte,
    Std.ExtHashMap.getElem?_insert,h y away]

theorem otherField (b : Boundary p s base state stop) (t : Machine) (x : Word) {i j : Nat}
    (hi : i+8 ≤ state.extent) (hj : j+8 ≤ state.extent)
    (align : i%8 = 0) (gap : i+8 ≤ j ∨ j+8 ≤ i) :
    readAt p (store p t (state.ctx+word i) x) (state.ctx+word j) =
      readAt p t (state.ctx+word j) := by
  apply mapped_equal
  intro k hk
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro l hl eq
  rw [← b.contiguous _ (dataSlot b i hi align) l hl] at eq
  have eq' := b.distinct (j+k) (by omega) (i+l) (by omega)
    (by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq)
  omega

open ShellConnEvent
open MplexHeader.RISCV64 (mapped_saved_word)

variable {m : Machine}

structure Holds (p : Placement) (s : Machine) (state : Args) (stop : Word) (m t : Machine) : Prop where
  same : Same (Temp p state) m t
  saved : Saved p state stop t
  frame : Same (owned p state) s t

theorem Holds.congr (h : Holds p s state stop m t) (eq : u.mem = t.mem) :
    Holds p s state stop m u :=
  ⟨h.same.congr eq,h.saved.congr eq,h.frame.congr eq⟩

theorem Holds.temp (h : Holds p s state stop m t) (saved : Saved p state stop u)
    (same : Same (Temp p state) t u) : Holds p s state stop m u :=
  ⟨h.same.trans same,saved,h.frame.trans same.allOwned⟩

theorem Same.monotone {P Q : Address → Prop} (h : Same P t u) (sub : ∀ x, P x → Q x) :
    Same Q t u := fun x outside => h x (fun hx => outside (sub x hx))

theorem Saved.keep (h : Saved p state stop t)
    (same : Same (fun x => ¬Temp p state x) t u) : Saved p state stop u := by
  have field (j : Nat) (fit : j+8 ≤ 160) :
      readAt p u (state.frame+word j) = readAt p t (state.frame+word j) := by
    apply Same.read same
    rintro x ⟨k,hk,addr⟩ no
    apply no
    exact ⟨j+k,by omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using addr⟩
  exact ⟨(field 0 (by decide)).trans h.s0,
    (field 8 (by decide)).trans h.s1,
    (field 16 (by decide)).trans h.s2,
    (field 24 (by decide)).trans h.s3,
    (field 32 (by decide)).trans h.s4,
    (field 40 (by decide)).trans h.s5⟩

theorem Holds.entryChange (b : Boundary p s base state stop) (h : Holds p s state stop m t)
    (i : Nat) (fit : i+8 ≤ 32) (align : i%8 = 0) (x : Word) :
    Holds p s state stop (store p m (state.ctx+word i) x) (store p t (state.ctx+word i) x) := by
  have extra : i+8 ≤ state.extent := by unfold Args.extent;omega
  have changes : Same (Buffer p state) t (store p t (state.ctx+word i) x) :=
    Same.write b (fun _ _ => rfl) (entrySlot b i fit align) ⟨i,extra,rfl⟩
  exact ⟨sameStore p h.same _ _,h.saved.keep (changes.monotone (fun x field stack =>
    b.stackSeparate x stack field)),h.frame.trans (changes.monotone (fun _ hit => .inr (.inl hit)))⟩

theorem eventSlot (b : Boundary p s base state stop) (i : Nat)
    (hi : i+8 ≤ state.request.extent) (align : i%8 = 0) :
    Slot state (state.events+word i) :=
  ⟨addAlign b.eventAligned i align,.inr (.inr ⟨i,hi,rfl⟩)⟩

def ListRegion (p : Placement) (state : Args) := InRange p state.events state.request.extent

theorem Holds.listChange (b : Boundary p s base state stop) (h : Holds p s state stop m t)
    (i : Nat) (hi : i+8 ≤ state.request.extent) (align : i%8 = 0) (x : Word) :
    Holds p s state stop (store p m (state.events+word i) x) (store p t (state.events+word i) x) := by
  have changes : Same (ListRegion p state) t (store p t (state.events+word i) x) :=
    Same.write b (fun _ _ => rfl) (eventSlot b i hi align) ⟨i,hi,rfl⟩
  exact ⟨sameStore p h.same _ _,h.saved.keep (changes.monotone (fun x hit =>
    (b.eventSeparate x hit).2)),h.frame.trans (changes.monotone (fun _ hit => .inr (.inr hit)))⟩

theorem Holds.append (b : Boundary p s base state stop) (h : Holds p s state stop m t)
    {q : Request} (valid : Valid q) (fits : Fits q) (extent : q.extent = state.request.extent) :
    Holds p s state stop (appendRecord (store p) state.events q m)
      (appendRecord (store p) state.events q t) := by
  have low : 24 ≤ q.cursor := by unfold Request.cursor;have := valid.header;omega
  have align : q.cursor%8 = 0 := by
    unfold Request.cursor
    have := valid.aligned
    have := valid.whole
    omega
  have hi : q.cursor+32 ≤ state.request.extent := by
    unfold Fits Request.room Request.length at fits
    omega
  have w0 := Holds.listChange b h 16 (by omega) (by decide) (word (newCount q))
  have w1 := Holds.listChange b w0 q.cursor (by omega) align (record q 0)
  have w2 := Holds.listChange b w1 (q.cursor+8) (by omega) (by omega) (record q 1)
  have w3 := Holds.listChange b w2 (q.cursor+16) (by omega) (by omega) (record q 2)
  have w4 := Holds.listChange b w3 (q.cursor+24) (by omega) (by omega) (record q 3)
  simp only [appendRecord,if_pos fits,dest]
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_eq_ofNat] using w4

theorem Holds.commit (b : Boundary p s base state stop) (h : Holds p s state stop m t)
    {q : Request} (valid : Valid q) (fits : Fits q) (extent : q.extent = state.request.extent) :
    Holds p s state stop (ShellDrop.commit (store p) state.ctx state.events q m)
      (ShellDrop.commit (store p) state.ctx state.events q t) := by
  have first := Holds.append b h valid fits extent
  have sock := Holds.entryChange b first 0 (by decide) (by decide) (-1)
  have status := Holds.entryChange b sock 16 (by decide) (by decide) 0
  have last := Holds.entryChange b status 24 (by decide) (by decide) 0
  simp only [ShellDrop.commit,if_pos fits]
  simpa only [word,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using last

end Libp2p.ShellFlush.RISCV64
