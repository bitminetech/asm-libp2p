import Proofs.ShellPollEventsRISCV64Boundary
import Proofs.ShellPollEventsRISCV64Interleavings
import Proofs.ShellPollEventsRISCV64RAM
import Proofs.ShellSizeRISCV64RAM
import Proofs.ShellPollEventsRISCV64Steps
import Proofs.ShellEntryRISCV64Steps
import Proofs.ShellPollEventsReference

namespace Libp2p.ShellPollEvents.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte patchWord applyPeerWrites patchWord_commute_peers
   mappedBytes_peers view_patch_peer put_patch_commute address_offset)

theorem Stable.trans {p : Placement} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u := ⟨st.1.trans tu.1, st.2.trans tu.2⟩

theorem stable_peers (p : Placement) (s : Machine) (writes : List (Address × BitVec 8))
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    apply Stable.trans ?_ (ih _ tail)
    exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert head w.2⟩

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

def ClosedSingle (p : Placement) (base input field output stop : Address) (i : Fin 7)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base input field output w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input field output stop : Address} {i : Fin 7} {s t u : Machine} {events : List Observation}
    (step : ClosedSingle p base input field output stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base input field output) t events u) :
    ClosedExecution base stop (PeerSafe p base input field output) s (observe base (siteAt i) s :: events) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 7)
    (atPC : t.regs.get? .PC = some (sitePC base i)) (target : Address)
    (handler : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) u)
    (atNext : u.regs.get? .nextPC = some target) :
    Step base stop (observe base (siteAt i) t) t (put u .PC target) := by
  obtain ⟨compressed, landing⟩ := b.profile t stable
  obtain ⟨word, low, upper⟩ := stable.site_grants b i
  have inSites := siteAt_mem i
  exact ⟨siteAt i, inSites,
    (fun eq => b.returnOutside _ inSites (Option.some.inj (atPC.symm.trans eq))), atPC,
    fetch_site imageHere b.even compressed inSites atPC word low upper,
    decoded_with_extensions t compressed landing inSites,
    retire_site inSites _ _ atPC handler atNext, rfl⟩

theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]
  rfl

theorem local_context {p : Placement} {s t : Machine} {base input field output : Address}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input field output w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) base := by
  refine ⟨stable.trans (stable_peers p t writes (fun w m => (safe w m).1)), ?_⟩
  exact image_peers p t base writes imageHere (fun w m i hi => (safe w m).2.1 i (by
    have extent : image.length ≤ executableExtent := by decide +kernel
    omega))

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

theorem prepared_regs_peers (base : Address) (i : Fin 7) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 7)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p base input (fieldAddress p s input array) output stop i t (writeAdvanced base i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes)
  have step := actual_step b stable' loaded i
    (show u.regs.get? .PC = some (sitePC base i) by simpa only [u, applyPeerWrites_regs] using atPC)
    (sequentialTarget base i) handler'
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step


theorem closed_return {p : Placement} {s t : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 7)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p base input (fieldAddress p s input array) output stop i t (jumpAdvanced base i t stop) := by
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

theorem closed_store {p : Placement} {s t : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base)
    (atPC : t.regs.get? .PC = some (sitePC base 4))
    (ptr : t.regs.get? .x12 = some output) (value : Address) (known : t.regs.get? .x10 = some value) :
    ClosedSingle p base input (fieldAddress p s input array) output stop 4 t (stored base (p.physical output) value t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 4) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 4 u) := stable'.put .nextPC _ rfl
  have grant := b.write _ before
  have patch := ShellEntry.RISCV64.output_vmem_from_RAM (word := value) grant b.outputAligned
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)] using ptr)
  have handler := execute_store_value (prepared base 4 u) _ value
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using known) patch
  have atNext : (patchWord (prepared base 4 u) (p.physical output) value).regs.get? .nextPC =
      some (sequentialTarget base 4) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base 4)
  have step := actual_step b stable' loaded 4 pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w member => (safe w member).2.2.2
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step

theorem closed_index {p : Placement} {s : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop)
    (imageHere : ImageMapped (p.view s) base) (ptr : s.regs.get? .x10 = some input)
    (atPC : s.regs.get? .PC = some (sitePC base 0)) :
    ClosedSingle p base input (fieldAddress p s input array) output stop 0 s
      (writeAdvanced base 0 s .x10 (indexWord p s input)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context (Stable.refl p s) imageHere writes safe
  let u := applyPeerWrites s writes
  have pc : u.regs.get? .PC = some (sitePC base 0) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 0 u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before input 8 .index).ordinary
  have unmasked := b.readUnmasked _ before input 8 .index
  have load := index_vmem_from_RAM status mode atStatus mp user translation ram b.inputAligned
    (show (prepared base 0 u).regs.get? .x10 = some input by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs,
        read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr)
    (BitVec.add_zero input) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (input + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w member => (safe w member).2.2.1 input 8 .index
  have bytes : mappedBytes (p.view (prepared base 0 u)) input 8 = indexWord p s input := by
    exact mappedBytes_peers p s _ 8 writes apart
  rw [bytes] at load
  have handler : (executeScalar (siteAt 0).scalar).run (prepared base 0 u) =
      .ok (.Retire_Success ()) (put (prepared base 0 u) .x10 (indexWord p s input)) :=
    ShellEntry.RISCV64.execute_load (prepared base 0 u) 0 (.Regidx 10) (.Regidx 10) _ _ rfl load
  have result := actual_step b stable' loaded 0 pc (sequentialTarget base 0) handler
    (by simp only [prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x10), read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

theorem closed_field {p : Placement} {s t : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (scaled : t.regs.get? .x11 = some (array + (indexWord p s input <<< (3 : Nat))))
    (atPC : t.regs.get? .PC = some (sitePC base 3)) :
    ClosedSingle p base input (fieldAddress p s input array) output stop 3 t
      (writeAdvanced base 3 t .x10 ((fieldWord p s input array).setWidth 64)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  let field := fieldAddress p s input array
  have pc : u.regs.get? .PC = some (sitePC base 3) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 3 u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before field 2 .revents).ordinary
  have unmasked := b.readUnmasked _ before field 2 .revents
  have aligned : field.toNat % 2 = 0 := address_even b.arrayBorrow.extent
  have load := field_vmem_from_RAM status mode atStatus mp user translation ram aligned
    (show (prepared base 3 u).regs.get? .x11 = some (array + (indexWord p s input <<< (3 : Nat))) by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs,
        read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using scaled)
    (show array + (indexWord p s input <<< (3 : Nat)) + 6#64 = field from rfl) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 2, p.physical (field + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w member => (safe w member).2.2.1 field 2 .revents
  have bytes : mappedBytes (p.view (prepared base 3 u)) field 2 = fieldWord p s input array := by
    change mappedBytes (p.view (applyPeerWrites t writes)) field 2 = _
    rw [mappedBytes_peers p t _ 2 writes apart, MemStable.view same]
    rfl
  rw [bytes] at load
  have handler : (executeScalar (siteAt 3).scalar).run (prepared base 3 u) =
      .ok (.Retire_Success ()) (put (prepared base 3 u) .x10 ((fieldWord p s input array).setWidth 64)) :=
    execute_load_field _ _ load
  have result := actual_step b stable' loaded 3 pc (sequentialTarget base 3) handler
    (by simp only [prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x10), read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.ShellPollEvents.RISCV64
