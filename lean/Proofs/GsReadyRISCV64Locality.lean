import Proofs.ShellPollSetRISCV64RAM
import Proofs.VarintGetRISCV64Steps
import Proofs.GsReadyRISCV64Boundary
import Proofs.GsReadyRISCV64Interleavings
import Proofs.VarintLengthRISCV64RAM
import Proofs.ShellSizeRISCV64RAM
import Proofs.GsReadyRISCV64Steps
import Proofs.ShellEntryRISCV64Steps
import Reference.GsReady
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.GsReady.RISCV64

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

def ClosedSingle (p : Placement) (base input output stop : Address) (i : Fin 14)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base input output stop w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input output stop : Address} {i : Fin 14} {s t u : Machine} {trace : List Observation}
    (step : ClosedSingle p base input output stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base input output stop) t trace u) :
    ClosedExecution base stop (PeerSafe p base input output stop) s (observe base (siteAt i) s :: trace) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 14)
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

theorem local_context {p : Placement} {s t : Machine} {base input output stop : Address}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input output stop w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) base := by
  refine ⟨stable.trans (stable_peers p t writes (fun w m => (safe w m).1)), ?_⟩
  exact image_peers p t base writes imageHere (fun w m i hi => (safe w m).2.1 i (by
    have extent : image.length ≤ executableExtent := by decide +kernel
    omega))

private theorem put_peers (s : Machine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r)
    (writes : List (Address × BitVec 8)) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    rw [ih]
    exact congrArg (fun m => applyPeerWrites m rest) (put_patch_commute s w.1 w.2 r v)

theorem prepared_regs_peers (base : Address) (i : Fin 14) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 14)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p base input output stop i t (writeAdvanced base i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes)
  have step := actual_step b stable' loaded i
    (show u.regs.get? .PC = some (sitePC base i) by simpa only [u, applyPeerWrites_regs] using atPC)
    (sequentialTarget base i) handler'
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step


/-- Branches use their actual taken target and compressed profile for each scheduled state. -/
theorem closed_control {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 14)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (taken : Bool) (target : Address)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs → Profile u →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ())
        (if taken then put u .nextPC target else u)) :
    ClosedSingle p base input output stop i t
      (if taken then jumpAdvanced base i t target else fallthrough base i t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have profile := b.profile _ (stable'.put .nextPC (sequentialTarget base i) rfl)
  have effect := handler (prepared base i u) (prepared_regs_peers base i t writes) profile
  cases taken with
  | false =>
    rw [if_neg Bool.noConfusion] at effect
    have step := actual_step b stable' loaded i pc _ effect (read_put _ _ _)
    simpa only [Bool.false_eq_true, if_false, u, observe_peers, fallthrough, prepared, put_peers] using step
  | true =>
    rw [if_pos rfl] at effect
    have step := actual_step b stable' loaded i pc target effect (read_put _ _ _)
    simpa only [if_true, u, observe_peers, jumpAdvanced, prepared, put_peers] using step

theorem closed_return {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 14)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p base input output stop i t (jumpAdvanced base i t stop) := by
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

theorem closed_store {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base)
    (atPC : t.regs.get? .PC = some (sitePC base 11))
    (ptr : t.regs.get? .x11 = some output) (value : Address) (known : t.regs.get? .x12 = some value) :
    ClosedSingle p base input output stop 11 t (stored base (p.physical output) value t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 11) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 11 u) := stable'.put .nextPC _ rfl
  have grant := b.write _ before
  have patch := VarintLength.RISCV64.output_vmem_from_RAM (word := value) grant b.outputAligned
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using ptr)
  have handler := execute_store_value (prepared base 11 u) _ value
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)] using known) patch
  have atNext : (patchWord (prepared base 11 u) (p.physical output) value).regs.get? .nextPC =
      some (sequentialTarget base 11) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base 11)
  have step := actual_step b stable' loaded 11 pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w member => (safe w member).2.2.2.1
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step

theorem closed_load {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (i : Fin 14) (atPC : t.regs.get? .PC = some (sitePC base i)) (ptr : t.regs.get? .x10 = some input)
    (offset : Nat) (fit : offset + 8 ≤ 88)
    (addr : Borrowed input (input + BitVec.ofNat 64 offset) 8)
    (aligned : (input + BitVec.ofNat 64 offset).toNat % 8 = 0)
    (offset_eq : sign_extend (m := 64) (BitVec.ofNat 12 offset) = BitVec.ofNat 64 offset)
    (dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = BitVec 64)
    (encoded : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 offset, .Regidx 10, dst, false, 8))
    (writesValue : ∀ (u : Machine) (v : BitVec 64),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p base input output stop i t
      (writeAdvanced base i t r (registerType.symm ▸ mappedBytes (p.view s) (input + BitVec.ofNat 64 offset) 8)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  let v := input + BitVec.ofNat 64 offset
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before v 8 addr).ordinary
  have unmasked := b.readUnmasked _ before v 8 addr
  have readPtr : (prepared base i u).regs.get? .x10 = some input := by
    simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs,
      read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr
  have load := ShellSize.RISCV64.input_vmem_from_RAM status mode atStatus mp user translation
    ram aligned readPtr rfl unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (v + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j inside
    dsimp only [v]
    rw [address_offset]
    exact (safe w member).2.2.1 _ (by omega)
  have bytes : mappedBytes (p.view (prepared base i u)) v 8 = mappedBytes (p.view s) v 8 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) v 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
  rw [bytes, ← offset_eq] at load
  have handler := ShellSize.RISCV64.execute_load (prepared base i u) (BitVec.ofNat 12 offset) dst
    (mappedBytes (p.view s) v 8) _ (writesValue _ _) load
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r (registerType.symm ▸ mappedBytes (p.view s) v 8)) := by
    rw [encoded]
    exact handler
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, v, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

theorem closed_state_load {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (i : Fin 14) (atPC : t.regs.get? .PC = some (sitePC base i)) (ptr : t.regs.get? .x10 = some input)
    (offset : Nat) (fit : offset + 4 ≤ 88)
    (addr : Borrowed input (input + BitVec.ofNat 64 offset) 4)
    (aligned : (input + BitVec.ofNat 64 offset).toNat % 4 = 0)
    (offset_eq : sign_extend (m := 64) (BitVec.ofNat 12 offset) = BitVec.ofNat 64 offset)
    (dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = BitVec 64)
    (encoded : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 offset, .Regidx 10, dst, true, 4))
    (writesValue : ∀ (u : Machine) (v : BitVec 64),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p base input output stop i t
      (writeAdvanced base i t r (registerType.symm ▸ extend_value true (mappedBytes (p.view s) (input + BitVec.ofNat 64 offset) 4))) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  let v := input + BitVec.ofNat 64 offset
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before v 4 addr).ordinary
  have unmasked := b.readUnmasked _ before v 4 addr
  have readPtr : (prepared base i u).regs.get? .x10 = some input := by
    simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs,
      read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr
  have load := ShellPollSet.RISCV64.socket_vmem_from_RAM status mode atStatus mp user translation
    ram aligned readPtr rfl unmasked
  have apart : ∀ w ∈ writes, ∀ j < 4, p.physical (v + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j inside
    dsimp only [v]
    rw [address_offset]
    exact (safe w member).2.2.1 _ (by omega)
  have bytes : mappedBytes (p.view (prepared base i u)) v 4 = mappedBytes (p.view s) v 4 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) v 4 = _
    rw [mappedBytes_peers p t _ 4 writes apart, MemStable.view same]
  rw [bytes, ← offset_eq] at load
  have handler := VarintGet.RISCV64.execute_load_value (prepared base i u) _ (.Regidx 10) dst
    (BitVec.ofNat 12 offset) true (mappedBytes (p.view s) v 4) (by decide)
    (writesValue _ _) load
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r (registerType.symm ▸ extend_value true (mappedBytes (p.view s) v 4))) := by
    rw [encoded]
    exact handler
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, v, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.GsReady.RISCV64
