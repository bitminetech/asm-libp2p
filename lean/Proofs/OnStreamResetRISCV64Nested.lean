import Proofs.OnStreamResetRISCV64Enter
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem childOwned {a : Address} (h : c.child.owned a) : c.owned a :=
  h.elim Or.inl (fun x => .inr (childLocal x))

theorem Stable.callee (st : Stable p s t) (h : StreamReset.RISCV64.Stable p t u) : Stable p s u :=
  st.trans ⟨h.registers,h.tags,h.effects,h.cycles,h.choices,h.ordinary⟩

theorem childRead {a : Address} {n : Nat} (h : c.child.readable a n) : c.readable a n := by
  rcases h with ⟨rfl,h|h⟩
  · exact ⟨rfl,.inr (.inl (.inr (.inl h)))⟩
  exact ⟨rfl,.inr (.inl (.inr (.inr h)))⟩

theorem frameApart (e : Boundary c p s) {a x : Address} (h : c.child.owned a)
    (lower : c.frame.toNat ≤ x.toNat) (upper : x.toNat < c.frame.toNat+16) :
    p.physical x ≠ p.physical a := by
  intro eq
  have space := e.space
  have hx : c.localMem.Contains x := by
    change (c.frame-32).toNat ≤ x.toNat ∧ x.toNat < (c.frame-32).toNat + 48
    unfold Call.frame at *
    bv_omega
  have same := e.injective _ _ (.inr hx) (childOwned h) eq
  subst a
  rcases h with h|h
  · exact e.disjoint _ h hx
  change (c.frame-32).toNat ≤ x.toNat ∧ x.toNat < (c.frame-32).toNat + 32 at h
  unfold Call.frame at lower h
  bv_omega

theorem separate (e : Boundary c p s) {a : Address} (h : c.child.owned a)
    {x : Address} (prot : c.child.protected x) : p.physical x ≠ p.physical a := by
  rcases prot with text|leaf|arg|⟨i,hi,rfl⟩
  · exact e.apart _ (childOwned h) _ (.inr (.inl text))
  · exact e.apart _ (childOwned h) _ (.inr (.inr (.inl leaf)))
  · change (c.frame+8).toNat ≤ x.toNat ∧ x.toNat < (c.frame+8).toNat+8 at arg
    have space := e.space
    apply frameApart e h <;> unfold Call.frame at arg ⊢ <;> bv_omega
  apply e.apart _ (childOwned h)
  left
  change c.text.Contains (address (address c.base 94) i)
  unfold address word StreamReset.word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.textValid _ (show 94 + i < 104 by omega)

theorem saveFoot (e : Boundary c p s) : Footprint c p s (saved c p s) :=
  footprintStep e (t:=s) (a:=c.frame) (fun _ _ => rfl) (.inl rfl) c.caller

theorem stagedFoot (e : Boundary c p s) : Footprint c p s (staged c p s) :=
  footprintStep e (saveFoot e) (a:=c.slot) (.inr (.inl rfl)) _

theorem stagedInputs (e : Boundary c p s) (h : found c.q) :
    StreamReset.Inputs (loadWord p (staged c p s)) c.state c.slot c.q.reset := by
  apply inputAt e.valid h e.inputs
  · exact written e (saved c p s) (a:=c.slot) (.inr (.inl rfl)) _
  intro i hi
  exact (scratch e (saved c p s) (a:=c.slot) (.inr (.inl rfl)) (fun _ k => slotByte e k)
    (word (slot c.q.row)) i hi).trans (scratch e s (a:=c.frame) (.inl rfl) (frameInside e) c.caller i hi)

theorem boundary (e : Boundary c p s) (h : found c.q) (a : Staged c p s t)
    (mem : t.mem = (staged c p s).mem) : StreamReset.RISCV64.Boundary c.child p t := by
  have space := e.space
  have align := e.stackAligned
  refine ⟨a.pc,a.state,a.arg,?_,slot_aligned e,a.sp,a.ra,e.valid.queue h,e.childValid,e.leafValid,
    ?_,?_,e.heapValid,?_,?_,e.leafEven,e.resumeEven,e.resumeOutside,e.resume,
    fun _ g z => e.disjoint _ g (childLocal z),e.childEven,e.childResumeEven,e.childOutside,
    e.stateAligned,?_,?_,e.childResume,
    fun _ g => e.profile _ (a.stable.callee g),fun _ g => e.fetchReset _ (a.stable.callee g),
    fun _ g => e.fetchLeaf _ (a.stable.callee g),
    fun _ g x n hr => e.read _ (a.stable.callee g) x n (childRead hr),
    fun _ g x n hr => e.readUnmasked _ (a.stable.callee g) x n (childRead hr),
    fun _ g => e.dataProfile _ (a.stable.callee g),
    fun _ g x w => e.write _ (a.stable.callee g) x (.inr (.inr w)),
    fun x g => e.contiguous x (.inr (.inr g)),fun x g => e.ordinary x (childOwned g),
    fun x y hx hy => e.injective x y (childOwned hx) (childOwned hy),fun _ g _ => separate e g⟩
  · change (c.stack-16+8).toNat+8 ≤ 2^64
    bv_omega
  · change (c.stack-16-32).toNat+32 ≤ 2^64
    bv_omega
  · change 32 ≤ (c.stack-16).toNat
    bv_omega
  · intro i hi
    have fit : StreamReset.RISCV64.image.length ≤ StreamReset.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ e.childValid i (Nat.lt_of_lt_of_le hi fit)
    have same := stagedFoot e (p.physical (c.child.base+word i)) (fun _ g => e.apart _ g _ (.inr (.inl text)))
    change (t.mem[(p.physical (c.child.base+word i)).toNat]?).getD 0 = _
    rw [mem,same]
    exact e.reset i hi
  · intro i hi
    have fit : HeapFree.RISCV64.image.length ≤ HeapFree.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ e.leafValid i (Nat.lt_of_lt_of_le hi fit)
    have same := stagedFoot e (p.physical (c.child.leaf.base+word i)) (fun _ g => e.apart _ g _ (.inr (.inr (.inl text))))
    change (t.mem[(p.physical (c.child.leaf.base+word i)).toNat]?).getD 0 = _
    rw [mem,same]
    exact e.callee i hi

  · change (c.stack-16).toNat % 16 = 0
    bv_omega
  · rw [StreamReset.RISCV64.sameRead p mem]
    exact stagedInputs e h

end Libp2p.OnStreamReset.RISCV64
