import Proofs.OnStreamWriteARM64Memory
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem slotRange (v : Valid q) (h : selected q ≠ 0) : selected q + 368 ≤ q.row.extent :=
  (AppStream.lookup_inside v.row q.row.read q.row.handle h).2

theorem stateAt (e : CallBoundary b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.row.extent) :
    m.read64 (ptr s+word i) = q.row.read i := by
  refine (st.read64 ?_).trans (e.stateWords i hi)
  exact fun j hj ha => (e.stackApart _ ha).1 (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem eventAt (e : CallBoundary b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ 32) : m.read64 (arg s+word i) = s.mem.read64 (arg s+word i) := by
  apply st.read64
  intro j hj ha
  exact (e.separate _ (.inl ha)).2.1 (subrange i (by omega) ⟨⟨j,hj⟩,rfl⟩)

theorem lookupWord (e : CallBoundary b s q) :
    AppStream.ARM64.result (probe b s) q.row.streams = word (selected q) := by
  have st := widen (savedAll s) (Q:=scratch s) (fun _ h => .inl h)
  have h : AppStream.ARM64.handle (probe b s) = q.row.handle :=
    (eventAt e st 16 (by decide)).trans e.fields.1.1
  have read (i : Nat) (hi : i+8 ≤ q.row.extent) :
      AppStream.ARM64.wordAt (probe b s) i = q.row.read i := stateAt e st i hi
  rw [AppStream.ARM64.result,h]
  unfold selected OnStreamClose.selected AppStream.lookup
  have hdr := AppStream.lookupLive_congr q.row.streams q.row.handle
    (AppStream.ARM64.wordAt (probe b s)) q.row.read (by
      intro h
      have inside := (OnStreamClose.in_table_iff e.valid.row).mpr h
      have bound := (OnStreamClose.slot_bound e.valid.row inside).2.2
      exact read (OnStreamClose.slot q.row) (by omega))
  rw [hdr]
  let n := Stream.lookup q.row.streams q.row.read q.row.handle
  by_cases found : n = 0
  · unfold n at found
    simp [found,AppStream.visibleOffset,word]
  have fit : n+368 ≤ q.row.extent := (AppStream.liveOffset_geometry e.valid.row q.row.read _ found).2
  have k := read (n+32) (by omega)
  have f := read (n+24) (by omega)
  unfold n at k f
  simp only [AppStream.visibleOffset,AppStream.flagsField,AppStream.kindField,k,f,word]
  rfl

theorem checkedValue (e : CallBoundary b s q) :
    (checked b s q).read64 (frame s+56) = word (selected q) := by
  rw [← lookupWord e]
  exact readWordWrite _ _ _

theorem checkedStable (b : Word) (s : State) (q : Request) :
    Stable (SafeStack s) (saved s) (checked b s q) := by
  let x := probe b s
  let y := AppStream.ARM64.invoke (b-80) x
  have right (i : Nat) (hi : i+8 ≤ 48) :
      ∀ a, Contains (AppStream.ARM64.frame x+word i) 8 a → SafeStack s a := by
    intro a ha
    left
    have eq : AppStream.ARM64.frame x = frame s-96+word 48 := by
      change frame s + 18446744073709551568#64 = _
      unfold word; bv_omega
    rw [eq,BitVec.add_assoc,← show word (48 + i) = word 48 + word i from BitVec.ofNat_add _ _] at ha
    exact subrange (48 + i) (by omega) ha
  have start : Stable (SafeStack s) (saved s) y.mem := by
    have first : ∀ a, Contains (AppStream.ARM64.frame x) 8 a → SafeStack s a := by
      simpa [word] using right 0 (by decide)
    unfold y x AppStream.ARM64.invoke
    simp only [AppStream.ARM64.prefixMemory]
    refine (((Stable.refl (SafeStack s) (saved s)).word (v:=x.readReg64 .x29) first).word (v:=x.readReg64 .lr) (right 8 (by decide))).word (v:=AppStream.ARM64.node (probe b s)) (right 16 (by decide)) |>.word (v:=AppStream.ARM64.output (probe b s)) (right 24 (by decide))
  have act (i : Stream.ARM64.StackWord) : ∀ a, Contains (Stream.ARM64.slot y i) 8 a → SafeStack s a := by
    intro a ha
    left
    have eq : Stream.ARM64.frame y = frame s-96 := by
      change frame s + 18446744073709551568#64 + 18446744073709551568#64 = _
      bv_omega
    rw [Stream.ARM64.slot,eq] at ha
    exact subrange (8 * i.val) (by have := i.isLt; omega) ha
  have stream : Stable (SafeStack s) (saved s) (Stream.ARM64.spent y 5) := by
    have loop (xs : List Stream.ARM64.StackWord) {m : Memory} (h : Stable (SafeStack s) (saved s) m) :
        Stable (SafeStack s) (saved s) (xs.foldl (Stream.ARM64.spill y) m) := by
      induction xs generalizing m with
      | nil => exact h
      | cons i xs ih =>
        rw [List.foldl_cons,Stream.ARM64.spill]
        exact ih (h.word (act i))
    exact loop _ start
  have o : ∀ a, Contains (Stream.ARM64.output y) 8 a → SafeStack s a := right 32 (by decide)
  have inner : Stable (SafeStack s) (saved s) (Stream.ARM64.finalMemory y q.row.streams) :=
    stream.word (v:=Stream.ARM64.result y q.row.streams) o
  unfold checked AppStream.ARM64.finalMemory
  change Stable _ _ ((Stream.ARM64.finalMemory y q.row.streams).write64 (frame s+56) _)
  exact inner.word (p:=frame s+56) (v:=AppStream.ARM64.result x q.row.streams) (fun _ h => .inr (innerWord s 16 (by decide) h))

end Libp2p.OnStreamWrite.ARM64
