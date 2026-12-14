import Requirements.KeepOutboundRISCV64
import Proofs.KeepOutboundRISCV64Fetch
import Proofs.QStreamOfRISCV64Support

namespace Libp2p.KeepOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr applyPeerWrites
  put_patch_commute address_offset region_contains_offset aligned_offset view_patch_peer)


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

theorem image_length : image.length = 200 := rfl

theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨⟨fun r h => (tu.1.regs r h).trans (st.1.regs r h), tu.1.tags.trans st.1.tags,
    tu.1.output.trans st.1.output, tu.1.cycles.trans st.1.cycles, tu.1.choices.trans st.1.choices⟩,
    st.2.trans tu.2⟩

theorem stable_put {p : Mapping} {s t : Machine} (st : Stable p s t) (r : Register)
    (x : RegisterType r) (var : volatile r = true) : Stable p s (put t r x) := by
  refine ⟨⟨?_, st.1.tags, st.1.output, st.1.cycles, st.1.choices⟩, st.2⟩
  intro k kept
  have other : k ≠ r := by intro eq; rw [eq, var] at kept; contradiction
  rw [read_put_other _ _ _ _ other]
  exact st.1.regs k kept

theorem stable_peers {p : Mapping} {s : Machine} (writes : List (Address × BitVec 8))
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w ws ih =>
    have edge : Stable p s (patchByte s w.1 w.2) :=
      ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert (ordinary w List.mem_cons_self) _⟩
    exact edge.trans (ih (fun x h => ordinary x (List.mem_cons_of_mem _ h)))

theorem stable_patch {p : Mapping} {s t : Machine} (st : Stable p s t) (a word : Address)
    (within : ∀ i < 8, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWord t a word) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact st
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨st.1.regs, st.1.tags, st.1.output, st.1.cycles, st.1.choices⟩,
        st.2.trans (RAMFrame.insert (within i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem put_peers (s : Machine) (r : Register) (v : RegisterType r) (writes : List (Address × BitVec 8)) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes :=
  QStreamOf.RISCV64.put_peers s r v writes

theorem frame_aligned {c : Call} {p : Mapping} {s : Machine} {saved : Fin 13 → Address}
    (e : Entry c p s saved) : c.frame.toNat % 16 = 0 := by
  unfold Call.frame
  rw [BitVec.toNat_sub_of_le (by simpa using e.stackExtent)]
  change (c.stack.toNat - 128) % 16 = 0
  have fit := e.stackExtent
  have align := e.stackAligned
  omega

theorem slot_aligned {c : Call} {p : Mapping} {s : Machine} {saved : Fin 13 → Address}
    (e : Entry c p s saved) (i : Fin 16) : (c.slot i).toNat % 8 = 0 := by
  unfold Call.slot
  have align := frame_aligned e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, show c.frame.toNat % 8 = 0 by omega]

theorem bytes_span {r : Region} (valid : r.Valid) (offset n : Nat) (fit : offset + n ≤ r.size) :
    Span r (byteIn r offset) n := by
  intro i bound
  unfold byteIn
  rw [address_offset]
  exact region_contains_offset _ valid _ (by omega)

theorem slot_span {c : Call} {p : Mapping} {s : Machine} {saved : Fin 13 → Address}
    (e : Entry c p s saved) (i : Fin 16) : Span (stackRegion c) (c.slot i) 8 :=
  bytes_span (e.valid _ (by simp [regions])) _ _ (by change i.val * 8 + 8 ≤ 128; have := i.isLt; omega)

theorem region_member_offset {r : Region} {a : Address} (inside : r.Contains a) :
    ∃ i < r.size, a = byteIn r i := by
  let i := a.toNat - r.base.toNat
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
  refine ⟨i, by dsimp [i]; omega, BitVec.eq_of_toNat_eq ?_⟩
  unfold byteIn
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have bound := a.isLt
  have off : i < 2^64 := by dsimp [i]; omega
  rw [Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt (by dsimp [i]; omega)]
  dsimp [i]
  omega

theorem registers_peer {c : Call} {p : Mapping} {s t : Machine}
    (st : Stable p s t) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) : Stable p s (applyPeerWrites t writes) :=
  st.trans (stable_peers writes (fun w h => (safe w h).1))

theorem images_peers {c : Call} {p : Mapping} {s : Machine}
    (image : ImageMapped (p.view s) c.base) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) c.base := by
  induction writes generalizing s with
  | nil => exact image
  | cons w ws ih =>
    apply ih _ (fun x h => safe x (List.mem_cons_of_mem _ h))
    intro i bound
    rw [view_patch_peer]
    · exact image i bound
    · exact (safe w List.mem_cons_self).2 (wrapCode c) (by simp [regions]) i (by
        rw [image_length] at bound
        change i < 202
        omega)

theorem outside_return {c : Call} {p : Mapping} {s : Machine} {saved : Fin 13 → Address}
    (e : Entry c p s saved) (i : Fin 83) : sitePC c.base i ≠ c.stop := by
  have distinct : wrapCode c ≠ stopRegion c := by
    intro eq
    have := congrArg Region.size eq
    exact (by decide : 202 ≠ 2) this
  have span := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  have outside := e.virtSeparate (wrapCode c) (by simp [regions]) (stopRegion c) (by simp [regions])
    distinct (siteAt i).offset (by change (siteAt i).offset < executableExtent; omega) 0 (by change 0 < 2; decide)
  simpa [byteIn, stopRegion, wrapCode, sitePC] using outside

theorem context {c : Call} {p : Mapping} {s t : Machine} {saved : Fin 13 → Address}
    (e : Entry c p s saved) (st : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 83) (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  obtain ⟨compressed, landing, _⟩ := e.profile t st
  have bounds := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  have valid := e.valid (wrapCode c) (by simp [regions])
  refine ⟨loaded, e.codeEven, ⟨compressed, landing⟩, pc, ?_, ?_, ?_⟩
  · exact (e.fetch t st _ _ (.inr rfl) (.inl (code_span _ valid _ _ bounds))).ordinary
  · exact (e.fetch t st _ _ (.inl rfl) (.inl (code_span _ valid _ _ (by omega)))).ordinary
  · have shifted : sitePC c.base i + 2#64 = c.base + BitVec.ofNat 64 ((siteAt i).offset + 2) := by
      unfold sitePC
      exact address_offset _ _ _
    rw [shifted]
    exact (e.fetch t st _ _ (.inl rfl) (.inl (code_span _ valid _ _ (by omega)))).ordinary

end Libp2p.KeepOutbound.RISCV64
