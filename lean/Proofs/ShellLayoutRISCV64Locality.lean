import Proofs.QEventRISCV64Support
import Proofs.ShellLayoutRISCV64Boundary
import Proofs.ShellLayoutRISCV64Interleavings

namespace Libp2p.ShellLayout.RISCV64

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

def ClosedSingle (p : Placement) (base input output stop : Address) (i : Fin 29)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base input output w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input output stop : Address} {i : Fin 29} {s t u : Machine} {events : List Observation}
    (step : ClosedSingle p base input output stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base input output) t events u) :
    ClosedExecution base stop (PeerSafe p base input output) s (observe base (siteAt i) s :: events) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 29)
    (atPC : t.regs.get? .PC = some (sitePC base i)) (target : Address)
    (handler : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) u)
    (atNext : u.regs.get? .nextPC = some target) :
    Step base stop (observe base (siteAt i) t) t (put u .PC target) := by
  obtain ⟨compressed, landing, mulEnabled, zmmul⟩ := b.profile t stable
  obtain ⟨word, low, upper⟩ := stable.site_grants b i
  have inSites := siteAt_mem i
  exact ⟨siteAt i, inSites,
    (fun eq => b.returnOutside _ inSites (Option.some.inj (atPC.symm.trans eq))), atPC,
    fetch_site imageHere b.even compressed inSites atPC word low upper,
    decoded_with_extensions t compressed landing mulEnabled zmmul inSites,
    retire_site inSites _ _ atPC handler atNext, rfl⟩

theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

theorem local_context {p : Placement} {s t : Machine} {base input output : Address}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input output w.1) :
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

theorem prepared_regs_peers (base : Address) (i : Fin 29) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 29)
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


theorem closed_branch {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 29)
    (atPC : t.regs.get? .PC = some (sitePC base i)) (target : Address)
    (take : Prop) [Decidable take]
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (currentlyEnabled .Ext_Zca).run u = .ok true u →
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if take then put u .nextPC target else u)) :
    ClosedSingle p base input output stop i t
      (if take then jumpAdvanced base i t target else fallthrough base i t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have profile := b.profile (prepared base i u) (stable'.put .nextPC (sequentialTarget base i) rfl)
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes) profile.1
  by_cases branch : take
  · rw [if_pos branch] at handler' ⊢
    have step := actual_step b stable' loaded i pc target handler' (read_put _ _ _)
    simpa only [u, observe_peers, jumpAdvanced, prepared, put_peers] using step
  · rw [if_neg branch] at handler' ⊢
    have step := actual_step b stable' loaded i pc (sequentialTarget base i) handler' (read_put _ _ _)
    simpa only [u, observe_peers, fallthrough, prepared, put_peers] using step

theorem closed_return {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 29)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p base input output stop i t (jumpAdvanced base i t stop) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  obtain ⟨c, l, _, _⟩ := b.profile _ (stable'.put .nextPC (sequentialTarget base i) rfl)
  have handler' := Libp2p.VarintLength.RISCV64.execute_return (prepared base i u) stop (sequentialTarget base i)
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x1 ≠ .nextPC)] using link)
    (read_put _ _ _) b.returnEven ⟨c,l⟩
  rw [← handler] at handler'
  have step := actual_step b stable' loaded i pc stop handler' (read_put _ _ _)
  simpa only [u, observe_peers, jumpAdvanced, prepared, put_peers] using step

theorem closed_store {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base)
    (idx : Fin 29) (k : Fin 6) (src : regidx) (disp : BitVec 12)
    (shape : (siteAt idx).scalar = .STORE (disp,src,.Regidx 11,8))
    (effective : output + sign_extend (m := 64) disp = fieldAt output k)
    (atPC : t.regs.get? .PC = some (sitePC base idx))
    (ptr : t.regs.get? .x11 = some output) (value : Address)
    (known : ∀ m : Machine, m.regs = (prepared base idx t).regs → (rX_bits src).run m = .ok value m) :
    ClosedSingle p base input output stop idx t (stored idx base (p.physical (fieldAt output k)) value t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base idx) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base idx u) := stable'.put .nextPC _ rfl
  have ptrKnown : (prepared base idx u).regs.get? .x11 = some output := by
    simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs,
      read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using ptr
  have patch := Libp2p.QEvent.RISCV64.output_vmem (value := value) (dst := .Regidx 11) disp
    effective (b.write k _ before) (b.outputAligned k)
    (by simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read (prepared base idx u) .x11 output ptrKnown])
  have handler : (executeScalar (siteAt idx).scalar).run (prepared base idx u) =
      .ok (.Retire_Success ()) (patchWord (prepared base idx u) (p.physical (fieldAt output k)) value) := by
    rw [shape]
    exact execute_store _ _ value src disp (known _ (prepared_regs_peers _ _ _ _)) patch
  have atNext : (patchWord (prepared base idx u) (p.physical (fieldAt output k)) value).regs.get? .nextPC =
      some (sequentialTarget base idx) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base idx)
  have step := actual_step b stable' loaded idx pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical (fieldAt output k) + BitVec.ofNat 64 i :=
    fun w member => (safe w member).2.2.2 k
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step

theorem closed_load_0 {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (ptr : t.regs.get? .x10 = some input)
    (atPC : t.regs.get? .PC = some (sitePC base 0)) :
    ClosedSingle p base input output stop 0 t (writeAdvanced base 0 t .x12 (mappedBytes (p.view s) input 8)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 0) := by simpa only [u, applyPeerWrites_regs] using atPC
  have beforeLoad : Stable p s (prepared base 0 u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ beforeLoad
  have ram := (b.read _ beforeLoad input (Or.inl rfl)).ordinary
  have unmasked := b.readUnmasked _ beforeLoad input (Or.inl rfl)
  have load := input_vmem_from_RAM status mode atStatus mp user translation ram b.inputAligned
    (show (prepared base 0 u).regs.get? .x10 = some input by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr)
    (BitVec.add_zero input) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (input + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j bound
    exact (safe w member).2.2.1 j (by omega)
  have bytes : mappedBytes (p.view (prepared base 0 u)) input 8 =
      mappedBytes (p.view s) input 8 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) input 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
  rw [bytes] at load
  have handler : (executeScalar (siteAt 0).scalar).run (prepared base 0 u) =
      .ok (.Retire_Success ()) (put (prepared base 0 u) .x12 (mappedBytes (p.view s) input 8)) :=
    execute_load (prepared base 0 u) 0 (.Regidx 12) _ _ rfl load
  have result := actual_step b stable' loaded 0 pc (sequentialTarget base 0) handler
    (by simp only [prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x12), read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

theorem closed_load_1 {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (ptr : t.regs.get? .x10 = some input)
    (atPC : t.regs.get? .PC = some (sitePC base 1)) :
    ClosedSingle p base input output stop 1 t (writeAdvanced base 1 t .x13 (mappedBytes (p.view s) (input + 8#64) 8)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 1) := by simpa only [u, applyPeerWrites_regs] using atPC
  have beforeLoad : Stable p s (prepared base 1 u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ beforeLoad
  have ram := (b.read _ beforeLoad (input + 8#64) (Or.inr rfl)).ordinary
  have unmasked := b.readUnmasked _ beforeLoad (input + 8#64) (Or.inr rfl)
  have load := input_vmem_from_RAM status mode atStatus mp user translation ram b.secondAligned
    (show (prepared base 1 u).regs.get? .x10 = some input by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr)
    (rfl) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical ((input + 8#64) + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j bound
    rw [address_offset input 8 j]
    exact (safe w member).2.2.1 (8+j) (by omega)
  have bytes : mappedBytes (p.view (prepared base 1 u)) (input + 8#64) 8 =
      mappedBytes (p.view s) (input + 8#64) 8 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) (input + 8#64) 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
  rw [bytes] at load
  have handler : (executeScalar (siteAt 1).scalar).run (prepared base 1 u) =
      .ok (.Retire_Success ()) (put (prepared base 1 u) .x13 (mappedBytes (p.view s) (input + 8#64) 8)) :=
    execute_load (prepared base 1 u) 8 (.Regidx 13) _ _ rfl load
  have result := actual_step b stable' loaded 1 pc (sequentialTarget base 1) handler
    (by simp only [prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x13), read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.ShellLayout.RISCV64
