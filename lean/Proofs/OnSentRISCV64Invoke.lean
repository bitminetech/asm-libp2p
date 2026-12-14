import Proofs.OnSentRISCV64Call

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false


def Call.offset (c : Call) (p : Mapping) (s : Machine) : Nat :=
  Conn.lookup c.geometry (c.wordsAt p s) (c.request p s).event.connection

theorem inputSpan {c : Call} {p : Mapping} {s : Machine}
    (b : Entry c p s) {k : Nat} (fits : k + 8 ≤ 32) : Span c.arg (c.input + BitVec.ofNat 64 k) 8 := by
  intro i hi
  rw [address_offset]
  exact region_contains_offset _ b.argValid _ (by change k + i < 32; omega)

theorem invocationHandle {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) :
    (c.request p t).event.connection = (c.request p s).event.connection :=
  invocationView b call b.frameInput (inputSpan b (k := 16) (by decide))

theorem invocationLive {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) :
    c.offset p t = c.offset p s := by
  unfold Call.offset Conn.lookup
  rw [invocationHandle b call]
  dsimp only
  split
  · rename_i valid
    have indexed := b.geometry.inState
    have fits : c.geometry.start + (c.request p s).event.connection.toNat % 2^32 * Conn.stride + 8 ≤ c.extent := by
      unfold Conn.stride at *
      omega
    rw [invocationState b call fits]
  · rfl

theorem checkedConn {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) :
    ∃ u, Conn.RISCV64.ClosedExecution c.lookup p (Conn.RISCV64.trace c.lookup p t) t u ∧
      Stable p s u ∧ u.regs.get? .PC = some (sequential c.base 6) ∧
      u.regs.get? .x2 = some c.lookup.stack ∧
      mappedBytes (p.view u) (c.stackWord 48) 8 = BitVec.ofNat 64 (c.offset p s) ∧
      Outside p t u [c.lookup.frame, c.lookup.out] := by
  have nested : Conn.RISCV64.Entry c.lookup p t :=
    ⟨nested_boundary b call, call.loaded.lookup, call.loaded.slot⟩
  obtain ⟨u, ran, stable, pc, _, sp, _, mem, frame⟩ := Conn.RISCV64.traced_execution nested
  change mappedBytes (p.view u) (c.stackWord 48) 8 = BitVec.ofNat 64 (c.offset p t) at mem
  rw [invocationLive b call] at mem
  exact ⟨u, ran, call.stable.afterConn stable, pc, sp, mem, frame⟩


theorem lookupPeer {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (b : Entry c p s) (safe : PeerSafe c p a) :
    Conn.RISCV64.PeerSafe c.lookup p a := by
  refine ⟨safe.1, ?_⟩
  intro reg member addr inside
  simp only [Conn.RISCV64.Call.loans, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe.2 c.lookupText (by simp [Call.regions]) addr inside
  · exact safe.2 c.slotText (by simp [Call.regions]) addr inside
  · exact safe.2 c.frame (by simp [Call.regions]) addr (nestedFrameContains inside)
  · exact safe.2 c.state (by simp [Call.regions]) addr inside
  · exact safe.2 c.arg (by simp [Call.regions]) addr (inputMember b inside)
  · exact safe.2 c.frame (by simp [Call.regions]) addr (resultContains b inside)

theorem nestedBeforeCaller {c : Call} {p : Mapping} {s a z : Machine} {e : Conn.RISCV64.Event}
    (b : Entry c p s) (checked : Conn.RISCV64.Step c.lookup e a z) :
    a.regs.get? .PC ≠ some c.returnPC := by
  cases checked with
  | @wrapper i _ _ _ fetched _ =>
    have bounds := Conn.RISCV64.site_bounds
      (show Conn.RISCV64.siteAt i ∈ Conn.RISCV64.sites from List.getElem_mem i.isLt)
    have inside : c.lookupText.Contains (Conn.RISCV64.sitePC c.lookup.base i) :=
      region_contains_offset _ b.lookupValid _ (by change (Conn.RISCV64.siteAt i).offset < Conn.RISCV64.executableExtent; omega)
    intro returned
    exact b.returnAway.2.1 (Option.some.inj (fetched.1.symm.trans returned) ▸ inside)
  | leaf _ checked =>
    obtain ⟨site, listed, _, pc, _, _, _, _⟩ := checked.site
    have bounds := (Slot.RISCV64.site_bounds listed).1
    have inside : c.slotText.Contains ((Conn.RISCV64.leafCall c.lookup).base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ b.slotValid _ (by change site.offset < Slot.RISCV64.executableExtent; omega)
    intro returned
    exact b.returnAway.2.2 (Option.some.inj (pc.symm.trans returned) ▸ inside)

theorem liftConn {c : Call} {p : Mapping} {s a z u : Machine}
    {events : List Conn.RISCV64.Event} {tail : List Event}
    (b : Entry c p s) (ran : Conn.RISCV64.ClosedExecution c.lookup p events a z)
    (after : ClosedRun c p tail z u) :
    ClosedRun c p (events.map Event.lookup ++ tail) a u := by
  induction ran with
  | done => exact after
  | step single rest ih =>
    refine .next (fun writes permit => ?_) (ih after)
    have actual := single writes (fun w member => lookupPeer b (permit w member))
    exact .lookup actual (nestedBeforeCaller b actual)

theorem invocationTrace {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) :
    Conn.RISCV64.trace c.lookup p s = Conn.RISCV64.trace c.lookup p t := by
  have handle : (Conn.RISCV64.leafCall c.lookup).handle p s =
      (Conn.RISCV64.leafCall c.lookup).handle p t := (invocationHandle b call).symm
  have header (inside : Slot.low32 ((Conn.RISCV64.leafCall c.lookup).handle p s) <
      Slot.countWord (Conn.RISCV64.leafCall c.lookup).table) :
      (Conn.RISCV64.leafCall c.lookup).header p s =
        (Conn.RISCV64.leafCall c.lookup).header p t := by
    let slot := Conn.RISCV64.leafCall c.lookup
    obtain ⟨off, fit, _, offset⟩ :=
      Slot.indexed_offset slot.table (Conn.valid_slot b.geometry) (slot.handle p s) inside
    change Slot.RISCV64.Call.header slot p s = Slot.RISCV64.Call.header slot p t
    unfold Slot.RISCV64.Call.header
    rw [← handle]
    change mappedBytes (p.view s) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8 =
      mappedBytes (p.view t) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8
    rw [offset]
    exact (invocationState b call (off := off) fit).symm
  rw [Conn.RISCV64.trace, Conn.RISCV64.trace, Conn.RISCV64.leafTrace_eq handle header]

theorem slotsApart {c : Call} {p : Mapping} {s : Machine}
    (b : Entry c p s) {i j : Fin 8} (apart : i ≠ j) :
    ∀ x < 8, ∀ y < 8, p.physical (c.stackWord (8 * i.val) + BitVec.ofNat 64 x) ≠
      p.physical (c.stackWord (8 * j.val)) + BitVec.ofNat 64 y := by
  intro x hx y hy eq
  have lx := frameWordSpan b.frameValid (a := c.stackWord (8 * i.val)) ⟨i,rfl⟩ x hx
  have ly := frameWordSpan b.frameValid (a := c.stackWord (8 * j.val)) ⟨j,rfl⟩ y hy
  rw [← b.contiguous _ (slot_permitted c p s j) y hy] at eq
  apply (b.frameInjective _ _ lx ly ?_) eq
  intro same
  change c.frameBase + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 x =
    c.frameBase + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 y at same
  rw [address_offset, address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  have left : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have right : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at nat
  exact apart (Fin.ext (by omega))

theorem nestedSaved {c : Call} {p : Mapping} {s t u : Machine}
    (b : Entry c p s) (frame : Outside p t u [c.lookup.frame, c.lookup.out])
    (i : Fin 8) (upper : 4 ≤ i.val) (notResult : i ≠ 6) :
    mappedBytes (p.view u) (c.stackWord (8 * i.val)) 8 = mappedBytes (p.view t) (c.stackWord (8 * i.val)) 8 := by
  apply frame.word_agree
  intro j hj reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rintro ⟨other, inside, eq⟩
  have word := frameWordSpan b.frameValid (a := c.stackWord (8 * i.val)) ⟨i,rfl⟩ j hj
  rcases member with rfl | rfl
  · apply b.frameInjective _ _ (nestedFrameContains inside) word _ eq
    intro same
    change c.lookup.descriptor.toNat ≤ other.toNat ∧
      other.toNat < c.lookup.descriptor.toNat + 32 at inside
    rw [frameAlias, workTop b] at inside
    have reserved : (c.stackWord (8 * i.val) + BitVec.ofNat 64 j).toNat =
        c.stack.toNat - 64 + 8 * i.val + j := by
      rw [Call.stackWord, address_offset, BitVec.toNat_add, show c.frameBase.toNat = _ from workTop b]
      have := b.stackFits
      have := c.stack.isLt
      have := i.isLt
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 8 * i.val + j < 2^64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [same, reserved] at inside
    have := b.stackFits
    omega
  · have inFrame := resultContains b inside
    change (c.stackWord 48).toNat ≤ other.toNat ∧ other.toNat < (c.stackWord 48).toNat + 8 at inside
    rw [resultToNat b] at inside
    let index := other.toNat - (c.stack.toNat - 16)
    have small : index < 8 := by dsimp [index]; omega
    have equal : other = c.stackWord 48 + BitVec.ofNat 64 index := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, resultToNat b, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : index < 2^64), Nat.mod_eq_of_lt (by omega)]
      dsimp [index]
      omega
    have phys := b.contiguous (c.stackWord 48) (slot_permitted c p s 6) index small
    exact slotsApart b notResult j hj index small (eq.symm.trans (equal ▸ phys))

end Libp2p.OnSent.RISCV64
