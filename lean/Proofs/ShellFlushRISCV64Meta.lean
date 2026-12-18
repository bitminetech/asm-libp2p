import Proofs.ShellFlushRISCV64Shift
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellConnEvent
open MplexHeader.RISCV64 (mapped_equal mapped_saved_word)
open ShellLayout.RISCV64 (patchWord_outside)

structure Meta (p : Placement) (q : Args) (t : Machine) (n : Nat) : Prop extends Header p q t n where
  socket : readAt p t q.ctx = q.lease.socket
  handle : readAt p t (q.ctx+8) = q.request.handle

variable {n : Nat}

theorem tempEntry (b : Boundary p s base state stop) (same : Same (Temp p state) t v)
    (i : Nat) (hi : i+8 ≤ 32) :
    readAt p v (state.ctx+word i) = readAt p t (state.ctx+word i) := by
  apply Same.read same
  rintro x ⟨j,hj,addr⟩ temp
  apply b.stackSeparate x temp
  exact ⟨i+j,by unfold Args.extent;omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using addr⟩


theorem Meta.temp (b : Boundary p s base state stop) (h : Meta p state t n)
    (same : Same (Temp p state) t v) : Meta p state v n := by
  have eq := tempEntry b same 0 (by decide)
  rw [show word 0 = 0#64 by rfl,BitVec.add_zero] at eq
  exact ⟨Header.keep b h.toHeader same (fun x hit => (b.eventSeparate x hit).2),
    eq.trans h.socket,(tempEntry b same 8 (by decide)).trans h.handle⟩

theorem Meta.start (b : Boundary p s base state stop) (same : Same (Temp p state) s v) :
    Meta p state v state.request.count :=
  Meta.temp b ⟨⟨b.extentRead,b.offsetRead,b.countRead⟩,b.socketRead,b.handleRead⟩ same

theorem otherEvent (b : Boundary p s base state stop) (t : Machine) (x : Word) {i j : Nat}
    (hi : i+8 ≤ state.request.extent) (hj : j+8 ≤ state.request.extent)
    (align : i%8 = 0) (gap : i+8 ≤ j ∨ j+8 ≤ i) :
    readAt p (store p t (state.events+word i) x) (state.events+word j) =
      readAt p t (state.events+word j) := by
  apply mapped_equal
  intro k hk
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro l hl eq
  rw [← b.contiguous _ (eventSlot b i hi align) l hl] at eq
  have eq' := b.eventDistinct (j+k) (by omega) (i+l) (by omega)
    (by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq)
  omega


theorem entryAfterList (b : Boundary p s base state stop) (same : Same (ListRegion p state) t v)
    (i : Nat) (hi : i+8 ≤ 32) :
    readAt p v (state.ctx+word i) = readAt p t (state.ctx+word i) := by
  apply Same.read same
  rintro x ⟨j,hj,addr⟩ hit
  apply (b.eventSeparate x hit).1
  exact ⟨i+j,by unfold Args.extent;omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using addr⟩

theorem Meta.put (b : Boundary p s base state stop) (h : Meta p state t n)
    (i : Nat) (hi : i+8 ≤ state.request.extent) (align : i%8 = 0) (x : Word)
    (whereAt : i = 16 ∨ 24 ≤ i) {m : Nat} (value : i = 16 → x = word m)
    (keep : i ≠ 16 → m = n) :
    Meta p state (store p t (state.events+word i) x) m := by
  have changes : Same (ListRegion p state) t (store p t (state.events+word i) x) :=
    Same.write b (fun _ _ => rfl) (eventSlot b i hi align) ⟨i,hi,rfl⟩
  have a := entryAfterList b changes 0 (by decide)
  have e := otherEvent b t x (i := i) (j := 0) hi (by omega) align (by omega)
  rw [show word 0 = 0#64 by rfl,BitVec.add_zero] at a e
  refine ⟨⟨e.trans h.extent,?_,?_⟩,a.trans h.socket,
    (entryAfterList b changes 8 (by decide)).trans h.handle⟩
  · exact (otherEvent b t x (j := 8) hi (by omega) align (by omega)).trans h.offset
  · by_cases eq : i = 16
    · subst i
      exact (mapped_saved_word p t _ x (b.contiguous _ (eventSlot b 16 hi align))).trans (value rfl)
    · rw [keep eq]
      exact (otherEvent b t x (j := 16) hi (by omega) align (by omega)).trans h.count

theorem Meta.append (b : Boundary p s base state stop) {q : Request}
    (h : Meta p state t q.count) (valid : Valid q) (fits : Fits q) (extent : q.extent = state.request.extent) :
    Meta p state (appendRecord (store p) state.events q t) (q.count+32) := by
  have low : 24 ≤ q.cursor := by unfold Request.cursor;have := valid.header;omega
  have align : q.cursor%8 = 0 := by
    unfold Request.cursor
    have := valid.aligned
    have := valid.whole
    omega
  have hi : q.cursor+32 ≤ state.request.extent := by
    unfold Fits Request.room Request.length at fits
    omega
  have w0 := Meta.put b h 16 (by omega) (by decide) (word (newCount q))
    (.inl rfl) (m := q.count+32) (by simp only [newCount,if_pos fits,Request.length];trivial)
    (fun ne => (ne rfl).elim)
  have w1 := Meta.put b w0 q.cursor (by omega) align (record q 0)
    (.inr (by omega)) (m := q.count+32) (by intro;omega) (fun _ => rfl)
  have w2 := Meta.put b w1 (q.cursor+8) (by omega) (by omega) (record q 1)
    (.inr (by omega)) (m := q.count+32) (by intro;omega) (fun _ => rfl)
  have w3 := Meta.put b w2 (q.cursor+16) (by omega) (by omega) (record q 2)
    (.inr (by omega)) (m := q.count+32) (by intro;omega) (fun _ => rfl)
  have w4 := Meta.put b w3 (q.cursor+24) (by omega) (by omega) (record q 3)
    (.inr (by omega)) (m := q.count+32) (by intro;omega) (fun _ => rfl)
  simp only [appendRecord,if_pos fits,dest]
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_eq_ofNat] using w4

end Libp2p.ShellFlush.RISCV64
