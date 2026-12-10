import Proofs.ShellEntryRISCV64Boundary
import Proofs.ShellEntryRISCV64Interleavings
import Proofs.ShellEntryRISCV64RAM
import Proofs.ShellSizeRISCV64RAM

namespace Libp2p.ShellEntry.RISCV64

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

def ClosedSingle (p : Placement) (base context input output stop : Address) (i : Fin 13)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base context input output w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base context input output stop : Address} {i : Fin 13} {s t u : Machine} {events : List Observation}
    (step : ClosedSingle p base context input output stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base context input output) t events u) :
    ClosedExecution base stop (PeerSafe p base context input output) s (observe base (siteAt i) s :: events) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 13)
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
  rfl

theorem local_context {p : Placement} {s t : Machine} {base context input output : Address}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base context input output w.1) :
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

theorem prepared_regs_peers (base : Address) (i : Fin 13) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 13)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p base context input output stop i t (writeAdvanced base i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes)
  have step := actual_step b stable' loaded i
    (show u.regs.get? .PC = some (sitePC base i) by simpa only [u, applyPeerWrites_regs] using atPC)
    (sequentialTarget base i) handler'
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step


theorem closed_branch {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 13)
    (atPC : t.regs.get? .PC = some (sitePC base i)) (target : Address)
    (take : Prop) [Decidable take]
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (currentlyEnabled .Ext_Zca).run u = .ok true u →
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if take then put u .nextPC target else u)) :
    ClosedSingle p base context input output stop i t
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

theorem closed_return {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 13)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p base context input output stop i t (jumpAdvanced base i t stop) := by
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

theorem closed_store {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base)
    (atPC : t.regs.get? .PC = some (sitePC base 10))
    (ptr : t.regs.get? .x12 = some output) (value : Address) (known : t.regs.get? .x14 = some value) :
    ClosedSingle p base context input output stop 10 t (stored base (p.physical output) value t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 10) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 10 u) := stable'.put .nextPC _ rfl
  have grant := b.write _ before
  have patch := output_vmem_from_RAM (word := value) grant b.outputAligned
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)] using ptr)
  have handler := execute_store (prepared base 10 u) _ value
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x14 ≠ .nextPC)] using known) patch
  have atNext : (patchWord (prepared base 10 u) (p.physical output) value).regs.get? .nextPC =
      some (sequentialTarget base 10) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base 10)
  have step := actual_step b stable' loaded 10 pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w member => (safe w member).2.2.2
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step

theorem closed_handle {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (ptr : t.regs.get? .x11 = some input)
    (atPC : t.regs.get? .PC = some (sitePC base 0)) :
    ClosedSingle p base context input output stop 0 t (writeAdvanced base 0 t .x11 (mappedBytes (p.view s) input 8)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 0) := by simpa only [u, applyPeerWrites_regs] using atPC
  have beforeLoad : Stable p s (prepared base 0 u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ beforeLoad
  have ram := (b.read _ beforeLoad input InputWord.handle).ordinary
  have unmasked := b.readUnmasked _ beforeLoad input InputWord.handle
  have load := handle_vmem_from_RAM status mode atStatus mp user translation ram (b.inputAligned _ InputWord.handle)
    (show (prepared base 0 u).regs.get? .x11 = some input by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using ptr)
    (BitVec.add_zero input) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (input + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j bound
    exact (safe w member).2.2.1 input InputWord.handle j bound
  have bytes : mappedBytes (p.view (prepared base 0 u)) input 8 =
      mappedBytes (p.view s) input 8 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) input 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
  rw [bytes] at load
  have handler : (executeScalar (siteAt 0).scalar).run (prepared base 0 u) =
      .ok (.Retire_Success ()) (put (prepared base 0 u) .x11 (mappedBytes (p.view s) input 8)) :=
    execute_load (prepared base 0 u) 0 (.Regidx 11) (.Regidx 11) _ _ rfl load
  have result := actual_step b stable' loaded 0 pc (sequentialTarget base 0) handler
    (by simp only [prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x11), read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

theorem closed_context_load {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (ptr : t.regs.get? .x10 = some context) (i : Fin 13)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (offset : BitVec 12) (srcWord : InputWord context input (context + sign_extend (m := 64) offset))
    (dst : Register) (reg : regidx) (coerce : Address → RegisterType dst) (neq : .nextPC ≠ dst)
    (scalar : (siteAt i).scalar = .LOAD (offset, .Regidx 10, reg, false, 8))
    (writeReg : ∀ (u : Machine) (v : Address), (wX_bits reg v).run u = .ok () (put u dst (coerce v))) :
    ClosedSingle p base context input output stop i t
      (writeAdvanced base i t dst (coerce (mappedBytes (p.view s) (context + sign_extend (m := 64) offset) 8))) := by
  intro peerWrites safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) peerWrites safe
  let u := applyPeerWrites t peerWrites
  let address := context + sign_extend (m := 64) offset
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have beforeLoad : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ beforeLoad
  have ram := (b.read _ beforeLoad address srcWord).ordinary
  have unmasked := b.readUnmasked _ beforeLoad address srcWord
  have load := Libp2p.ShellSize.RISCV64.input_vmem_from_RAM status mode atStatus mp user translation ram
    (b.inputAligned _ srcWord)
    (show (prepared base i u).regs.get? .x10 = some context by
      simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr)
    rfl unmasked
  have apart : ∀ w ∈ peerWrites, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w member => (safe w member).2.2.1 address srcWord
  have bytes : mappedBytes (p.view (prepared base i u)) address 8 = mappedBytes (p.view s) address 8 := by
    change mappedBytes (p.view (applyPeerWrites t peerWrites)) address 8 = _
    rw [mappedBytes_peers p t _ 8 peerWrites apart, MemStable.view same]
  rw [bytes] at load
  have handler : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) dst (coerce (mappedBytes (p.view s) address 8))) := by
    rw [scalar]
    exact execute_load _ offset (.Regidx 10) reg _ _ (writeReg _ _) load
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) handler
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.ShellEntry.RISCV64
