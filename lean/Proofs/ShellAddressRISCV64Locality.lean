import Proofs.ShellAddressRISCV64Memory
import Proofs.ShellAddressRISCV64Fetch
import Proofs.ShellAddressRISCV64Interleavings

namespace Libp2p.ShellAddress.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites mappedBytes_peers view_patch_peer put_patch_commute address_offset aligned_offset)
set_option linter.unusedSimpArgs false

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (tu.registers r unchanged).trans (st.registers r unchanged),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices⟩

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨Kept.refl s, RAMFrame.refl _ _⟩

theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, stable.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [permitted] at unchanged

def jumpAdvanced (base : Address) (i : Fin 40) (t : Machine) (target : Address) : Machine :=
  put (put (prepared base i t) .nextPC target) .PC target

theorem next_pc (base : Address) (i j : Fin 40)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem stable_write {p : Placement} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 40) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((h.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_jump {p : Placement} {s t : Machine} (h : Stable p s t) (base : Address)
    (i : Fin 40) (target : Address) : Stable p s (jumpAdvanced base i t target) :=
  ((h.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem image_frame {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (memory : MemoryFrame p output s t)
    (loaded : ImageMapped (p.view s) base) : ImageMapped (p.view t) base := by
  intro i hi
  have existsCode : Code p base (p.physical (base + BitVec.ofNat 64 i)) := by
    exact ⟨i, Nat.lt_of_lt_of_le hi (by decide +kernel : image.length ≤ executableExtent), rfl⟩
  have same := memory _ (fun overlap => b.separate _ overlap (.inl existsCode))
  change (t.mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [same]
  exact loaded i hi

theorem span_offset (base : Address) (bound off n : Nat) (valid : (⟨base, bound⟩ : Region).Valid)
    (extent : off + n ≤ bound) : Span ⟨base, bound⟩ (base + BitVec.ofNat 64 off) n := by
  intro i inside
  rw [address_offset]
  exact Libp2p.VarintLength.RISCV64.region_contains_offset _ valid _ (show off + i < bound by omega)

theorem image_peers (p : Placement) (s : Machine) (base : Address)
    (writes : List (Address × BitVec 8)) (loaded : ImageMapped (p.view s) base)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    apply ih _ ?_ tail
    intro i bound
    rw [view_patch_peer p s w.1 _ w.2 (head i bound)]
    exact loaded i bound

def ClosedSingle (p : Placement) (initial : Machine) (base input output length stop : Address) (i : Fin 40)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p initial base input output length stop w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input output length stop : Address} {i : Fin 40} {initial s t u : Machine} {trace : List Observation}
    (step : ClosedSingle p initial base input output length stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p initial base input output length stop) t trace u) :
    ClosedExecution base stop (PeerSafe p initial base input output length stop) s (observe base (siteAt i) s :: trace) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 40)
    (atPC : t.regs.get? .PC = some (sitePC base i)) (target : Address)
    (handler : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) u)
    (atNext : u.regs.get? .nextPC = some target) :
    Step base stop (observe base (siteAt i) t) t (put u .PC target) := by
  obtain ⟨compressed, landing⟩ := b.profile t stable
  have bounds := site_bounds (siteAt_mem i)
  have span4 := code_span base b.codeValid (siteAt i).offset 4 bounds.1
  have span2 := code_span base b.codeValid (siteAt i).offset 2 (by omega)
  have spanHigh : Span ⟨base, executableExtent⟩ (sitePC base i + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base b.codeValid _ 2 (by omega)
  have word := (b.fetch t stable _ 4 (.inr rfl) span4).ordinary
  have low := (b.fetch t stable _ 2 (.inl rfl) span2).ordinary
  have upper := (b.fetch t stable _ 2 (.inl rfl) spanHigh).ordinary
  have inSites := siteAt_mem i
  exact ⟨siteAt i, inSites,
    (fun eq => b.returnOutside _ inSites (Option.some.inj (atPC.symm.trans eq))), atPC,
    fetch_site imageHere b.even compressed inSites atPC word low upper,
    decoded_with_extensions t compressed landing inSites,
    retire_site inSites _ _ atPC handler atNext, rfl⟩

theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

theorem local_context {p : Placement} {initial t : Machine} {base input output length stop : Address}
    (stable : Stable p initial t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p initial base input output length stop w.1) :
    Stable p initial (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) base := by
  have peer := Libp2p.ShellRoom.RISCV64.stable_peers p t writes (fun w m => (safe w m).1)
  refine ⟨⟨?_, stable.2.trans peer.2⟩, ?_⟩
  · exact ⟨fun r keep => by rw [applyPeerWrites_regs]; exact stable.1.registers r keep,
      peer.1.tags.trans stable.1.tags, peer.1.effects.trans stable.1.effects,
      peer.1.cycles.trans stable.1.cycles, peer.1.choices.trans stable.1.choices⟩
  exact image_peers p t base writes imageHere (fun w m i hi hit => (safe w m).2
    (.inl ⟨i, Nat.lt_of_lt_of_le hi (by decide +kernel : image.length ≤ executableExtent), hit⟩))

theorem put_peers (s : Machine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r)
    (writes : List (Address × BitVec 8)) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    rw [ih]
    exact congrArg (fun m => applyPeerWrites m rest) (put_patch_commute s w.1 w.2 r v)

theorem prepared_regs_peers (base : Address) (i : Fin 40) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 40)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p s base input output length stop i t (writeAdvanced base i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes)
  have step := actual_step b stable' loaded i
    (show u.regs.get? .PC = some (sitePC base i) by simpa only [u, applyPeerWrites_regs] using atPC)
    (sequentialTarget base i) handler'
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step


theorem closed_return {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 40)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p s base input output length stop i t (jumpAdvanced base i t stop) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  obtain ⟨c, l⟩ := b.profile _ (stable'.put .nextPC (sequentialTarget base i) rfl)
  have handler' := Libp2p.VarintLength.RISCV64.execute_return (prepared base i u) stop (sequentialTarget base i)
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x1 ≠ .nextPC)] using link)
    (read_put _ _ _) b.returnEven ⟨c,l⟩
  rw [← handler] at handler'
  have step := actual_step b stable' loaded i pc stop handler' (read_put _ _ _)
  simpa only [u, observe_peers, jumpAdvanced, prepared, put_peers] using step


theorem observe_public {base inp out len : Address} {t : Machine} (i : Fin 40)
    (a : t.regs.get? .x10 = some inp) (b : t.regs.get? .x12 = some out) (c : t.regs.get? .x11 = some len) :
    observe base (siteAt i) t = publicEvent base inp out len i.val := by
  have listed : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 := by have := i.isLt; omega
  obtain ⟨i, bound⟩ := i
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observe, publicEvent, siteAt, sites, a, b, c] <;> rfl

end Libp2p.ShellAddress.RISCV64
