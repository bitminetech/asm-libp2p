import Proofs.GossipInReadyRISCV64Locality
import Proofs.MplexHeaderRISCV64Boundary

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

open VarintLength.RISCV64 (aligned_offset)

theorem slotAligned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 6) :
    (c.slot i.val).toNat % 8 = 0 := by
  have fit := e.stackFits
  have aligned := e.stackAligned
  have bound := i.isLt
  have f : c.frameBase.toNat = c.stack.toNat - 48 :=
    BitVec.toNat_sub_of_le (show 48#64 ≤ c.stack from fit)
  have extent := c.stack.isLt
  have localFit : 8 * i.val < 2^64 := by omega
  have totalFit : c.stack.toNat - 48 + 8 * (Fin.val i) < (2^64 : Nat) := by omega
  unfold Call.slot address
  rw [BitVec.toNat_add, f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt localFit, Nat.mod_eq_of_lt totalFit]
  omega

theorem slotSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 6) :
    Span c.frame (c.slot i.val) 8 := by
  intro j hj
  unfold Call.slot address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_contains_offset c.frame e.frameValid _ (by change 8 * (Fin.val i)+j < 48; have := i.isLt; omega)

theorem slotDistinct {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i j : Fin 6) (apart : i ≠ j) :
    ∀ a < 8, ∀ b < 8,
      p.physical (address (c.slot i.val) a) ≠ p.physical (address (c.slot j.val) b) := by
  intro a ha b hb
  apply e.injectiveFrame _ _ (slotSpan e i a ha) (slotSpan e j b hb)
  intro eq
  unfold Call.slot address at eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp eq)
  have ai : 8 * (Fin.val i)+a < 2^64 := by have := i.isLt; omega
  have bj : 8 * (Fin.val j)+b < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ai, Nat.mod_eq_of_lt bj] at n
  apply apart
  exact Fin.ext (by omega)

structure StateAt (c : Call) (p : Mapping) (s t : Machine) (n : Nat) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  memory : t.mem = (stage c p s n).mem

theorem stackAlign (e : Entry c p s) : c.frameBase.toNat % 16 = 0 := by
  have fit := e.stackFits
  have align := e.stackAligned
  change (c.stack - 48#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (show 48#64 ≤ c.stack from fit), show (48#64).toNat = 48 from rfl]
  omega

theorem slotValid (e : Entry c p s) (i : Fin 6) : (⟨c.slot i.val,8⟩ : Region).Valid := by
  have extent := e.frameValid
  have hi := i.isLt
  change c.frameBase.toNat + 48 ≤ 2^64 at extent
  change (c.frameBase + BitVec.ofNat 64 (8 * (Fin.val i))).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem headerSize (e : Entry c p s) : 2008 ≤ c.request.bytes := by
  have lo := e.geometry.streams.offsetAfterHeader
  have hi := e.geometry.streams.tableFits
  change 2008 ≤ c.request.streamTable.toNat at lo
  omega

theorem stateSpan (e : Entry c p s) {k : Nat} (fit : k+8 ≤ c.request.bytes) :
    Span c.state (address c.request.state k) 8 := by
  intro i hi
  unfold address
  rw [address_offset]
  exact region_contains_offset c.state e.geometry.stateSpan _ (by change k + i < c.request.bytes; omega)

theorem slotSafe (c : Call) (i : Fin 6) : c.writable (c.slot i.val) := .inl ⟨i,rfl⟩

theorem StateAt.view {n : Nat} (st : StateAt c p s t n) :
    p.view t = p.view (stage c p s n) := by simp only [Placement.view,st.memory]

theorem StateAt.word {n : Nat} (st : StateAt c p s t n) (e : Entry c p s)
    (limit : n ≤ 6) (i : Fin 6) (done : i.val < n) :
    mappedBytes (p.view t) (c.slot i.val) 8 = savedValue c i.val := by
  rw [st.view]
  clear st
  induction n with
  | zero => omega
  | succ n ih =>
    have lt : n < 6 := by omega
    rw [stage]
    by_cases hit : i.val = n
    · subst n
      exact MplexHeader.RISCV64.mapped_saved_word _ _ _ _ (e.contiguous _ (slotSafe c i))
    · rw [e.unchanged (slotSafe c ⟨n,lt⟩) _ (slotDistinct e i ⟨n,lt⟩ (by intro h; exact hit (congrArg Fin.val h)))]
      exact ih (by omega) (by omega)

theorem StateAt.kept {n : Nat} (st : StateAt c p s t n) (e : Entry c p s)
    (limit : n ≤ 6) {a : Address}
    (apart : ∀ i < 8, ∀ b, c.frame.Contains b → p.physical b ≠ p.physical (address a i)) :
    mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  rw [st.view]
  clear st
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < 6 := by omega
    rw [stage, e.unchanged (slotSafe c ⟨n,lt⟩) _ (fun i hi j hj =>
      (apart i hi _ (slotSpan e ⟨n,lt⟩ j hj)).symm)]
    exact ih (by omega)

theorem StateAt.state {n : Nat} (st : StateAt c p s t n) (e : Entry c p s)
    (limit : n ≤ 6) (k : Nat) (fit : k + 8 ≤ c.request.bytes) :
    mappedBytes (p.view t) (address c.request.state k) 8 = c.request.read (address c.request.state k) :=
  (st.kept e limit (fun i hi b mem => e.frameState b mem _ (stateSpan e fit i hi))).trans
    (e.stateWord k fit)

theorem StateAt.query {n : Nat} (st : StateAt c p s t n) (e : Entry c p s)
    (limit : n ≤ 6) : mappedBytes (p.view t) c.request.query 8 = c.request.streamOffset := by
  rw [st.kept (a := c.request.query) e limit (fun i hi b mem => e.frameInput b mem _
    (region_contains_offset c.arg e.geometry.querySpan i hi))]
  simpa [address, Input.streamOffset] using e.queryWord 0 (by decide)

theorem StateAt.advance {n : Nat} (st : StateAt c p s t n) (stable : Stable p s u)
    (mem : u.mem = t.mem) : StateAt c p s u n :=
  ⟨stable, st.loaded.memory mem, mem.trans st.memory⟩

theorem StateAt.save {n : Nat} (st : StateAt c p s t n) (e : Entry c p s)
    (fit : n < 6) (stable : Stable p s u)
    (mem : u.mem = (patchWord t (p.physical (c.slot n)) (savedValue c n)).mem) :
    StateAt c p s u (n+1) := by
  refine ⟨stable, (e.patchLoaded st.loaded (slotSafe c ⟨n,fit⟩) _).memory mem, ?_⟩
  rw [mem,stage]
  exact congrArg (fun m => (patchWord {t with mem := m} (p.physical (c.slot n)) (savedValue c n)).mem) st.memory

end Libp2p.GossipInReady.RISCV64
