import Proofs.ActionShrinkRISCV64Boundary
import Proofs.ActionShrinkRISCV64Interleavings
import Proofs.VarintLengthRISCV64RAM
import Proofs.ShellSizeRISCV64RAM
import Proofs.VarintGetRISCV64Steps
import Proofs.ShellEntryRISCV64Steps
import Proofs.ActionShrinkReference

namespace Libp2p.ActionShrink.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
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

def ClosedSingle (p : Placement) (base input action count stop : Address) (i : Fin 9)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base input action count stop w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input action count stop : Address} {i : Fin 9} {s t u : Machine} {trace : List Observation}
    (step : ClosedSingle p base input action count stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base input action count stop) t trace u) :
    ClosedExecution base stop (PeerSafe p base input action count stop) s (observe base (siteAt i) s :: trace) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 9)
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
  simp [observe, argValue, applyPeerWrites_regs]

theorem local_context {p : Placement} {s t : Machine} {base input action count stop : Address}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input action count stop w.1) :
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

theorem prepared_regs_peers (base : Address) (i : Fin 9) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 9)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p base input action count stop i t (writeAdvanced base i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have handler' := handler (prepared base i u) (prepared_regs_peers base i t writes)
  have step := actual_step b stable' loaded i
    (show u.regs.get? .PC = some (sitePC base i) by simpa only [u, applyPeerWrites_regs] using atPC)
    (sequentialTarget base i) handler'
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step


theorem closed_return {p : Placement} {s t : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 9)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (handler : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0))
    (link : t.regs.get? .x1 = some stop) :
    ClosedSingle p base input action count stop i t (jumpAdvanced base i t stop) := by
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

set_option linter.unusedSimpArgs false in
private theorem word_store {s : Machine} {address physical word : Address} (ptr : regidx)
    (ram : VarintLength.RISCV64.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits ptr).run s = .ok address s) :
    (vmem_write ptr 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := VarintLength.RISCV64.virtualWordWrite ram aligned word
  simp only [EStateM.run] at reads unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, reads, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem closed_store {p : Placement} {s t : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 9)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (value : Address) (half : Fin 2) (ptr src : regidx)
    (aligned : (stateAddr action count half).toNat % 8 = 0)
    (encoded : (siteAt i).scalar = .STORE (0, src, ptr, 8))
    (pointer : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (rX_bits ptr).run u = .ok (stateAddr action count half) u)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (rX_bits src).run u = .ok value u) :
    ClosedSingle p base input action count stop i t
      (stored base (p.physical (stateAddr action count half)) value i t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  have grant := b.write _ before half
  have patch := word_store (word := value) ptr grant aligned (pointer _ (prepared_regs_peers base i t writes))
  have handler : (executeScalar (siteAt i).scalar).run (prepared base i u) = .ok (.Retire_Success ())
      (patchWord (prepared base i u) (p.physical (stateAddr action count half)) value) := by
    rw [encoded]
    exact VarintGet.RISCV64.execute_store_value _ _ ptr src 0 value
      (source _ (prepared_regs_peers base i t writes)) patch
  have atNext : (patchWord (prepared base i u) (p.physical (stateAddr action count half)) value).regs.get? .nextPC =
      some (sequentialTarget base i) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base i)
  have step := actual_step b stable' loaded i pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ j < 8, w.1 ≠ p.physical (stateAddr action count half) + BitVec.ofNat 64 j :=
    fun w member => (safe w member).2.2.2.1 half
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step

private theorem word_load {mapping : LinuxMapping} {s : Machine} {address : Address}
    (ptr : regidx) (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits ptr).run s = .ok address s)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read ptr 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have source : (get_transformed_data_addr ptr 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

set_option maxHeartbeats 2000000 in
theorem closed_load {p : Placement} {s t : Machine} {base input action count stop address : Address}
    (b : Boundary p s base input action count stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (i : Fin 9) (atPC : t.regs.get? .PC = some (sitePC base i))
    (addr : Borrowed input action count address) (aligned : address.toNat % 8 = 0)
    (ptr dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = BitVec 64)
    (encoded : (siteAt i).scalar = .LOAD (0, ptr, dst, false, 8))
    (reads : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits ptr).run u = .ok address u)
    (writesValue : ∀ (u : Machine) (v : BitVec 64),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p base input action count stop i t
      (writeAdvanced base i t r (registerType.symm ▸ mappedBytes (p.view s) address 8)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before address addr).ordinary
  have unmasked := b.readUnmasked _ before address addr
  have load := word_load ptr status mode atStatus mp user translation ram aligned
    (reads _ (prepared_regs_peers base i t writes)) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j inside
    cases addr with
    | request => exact (safe w member).2.2.1 j inside
    | size =>
      have place := b.bytePlacement 0 j inside
      change p.physical (action + BitVec.ofNat 64 j) = p.physical action + BitVec.ofNat 64 j at place
      rw [place]
      exact ((safe w member).2.2.2.1 0 j inside).symm
    | count =>
      have place := b.bytePlacement 1 j inside
      change p.physical (count + BitVec.ofNat 64 j) = p.physical count + BitVec.ofNat 64 j at place
      rw [place]
      exact ((safe w member).2.2.2.1 1 j inside).symm
  have bytes : mappedBytes (p.view (prepared base i u)) address 8 = mappedBytes (p.view s) address 8 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
  rw [bytes] at load
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r
        (registerType.symm ▸ mappedBytes (p.view s) address 8)) := by
    rw [encoded]
    apply VarintGet.RISCV64.execute_load_value _ _ ptr dst 0 false _ (by decide) _ load
    have unchanged : extend_value false (mappedBytes (p.view s) address 8) =
        mappedBytes (p.view s) address 8 := by
      change ((mappedBytes (p.view s) address 8).signExtend 64) = _
      exact BitVec.signExtend_eq _
    rw [unchanged]
    exact writesValue _ _
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.ActionShrink.RISCV64
