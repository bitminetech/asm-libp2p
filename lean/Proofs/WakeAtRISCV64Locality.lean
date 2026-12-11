import Proofs.WakeAtRISCV64Boundary
import Proofs.WakeAtRISCV64Interleavings
import Proofs.VarintLengthRISCV64RAM
import Proofs.WakeAtRISCV64RAM
import Proofs.WakeAtRISCV64Steps
import Proofs.ShellEntryRISCV64Steps
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.WakeAt.RISCV64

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

def ClosedSingle (p : Placement) (base input output stop : Address) (i : Fin 6)
    (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p base input output stop w.1) →
    Step base stop (observe base (siteAt i) s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons
    {p : Placement} {base input output stop : Address} {i : Fin 6} {s t u : Machine} {trace : List Observation}
    (step : ClosedSingle p base input output stop i s t)
    (rest : ClosedExecution base stop (PeerSafe p base input output stop) t trace u) :
    ClosedExecution base stop (PeerSafe p base input output stop) s (observe base (siteAt i) s :: trace) u :=
  .next step rest

theorem actual_step {p : Placement} {s t u : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 6)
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

theorem prepared_regs_peers (base : Address) (i : Fin 6) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]

theorem closed_write {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 6)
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


theorem closed_return {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base) (i : Fin 6)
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


theorem readX10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

theorem readX11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

theorem readX12 (s : Machine) (v : Address) (known : s.regs.get? .x12 = some v) :
    (rX_bits (.Regidx 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]

theorem readX13 (s : Machine) (v : Address) (known : s.regs.get? .x13 = some v) :
    (rX_bits (.Regidx 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]

theorem closed_store {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (imageHere : ImageMapped (p.view t) base)
    (atPC : t.regs.get? .PC = some (sitePC base 3))
    (ptr : t.regs.get? .x10 = some output) (value : Address) (known : t.regs.get? .x12 = some value) :
    ClosedSingle p base input output stop 3 t (stored base (p.physical output) value t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable imageHere writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base 3) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base 3 u) := stable'.put .nextPC _ rfl
  have grant := b.write _ before
  have patch := output_vmem_from_RAM (word := value) grant b.outputAligned
    (readX10 _ _ (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using ptr))
  have handler := execute_store_value (prepared base 3 u) _ value
    (by simpa only [u, prepared_regs_peers, prepared, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)] using known) patch
  have atNext : (patchWord (prepared base 3 u) (p.physical output) value).regs.get? .nextPC =
      some (sequentialTarget base 3) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequentialTarget base 3)
  have step := actual_step b stable' loaded 3 pc _ handler atNext
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w member => (safe w member).2.2.2.1
  simpa only [u, observe_peers, stored, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using step


theorem closed_load {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (i : Fin 6) (atPC : t.regs.get? .PC = some (sitePC base i))
    (address : Address) (loan : address = input ∨ address = output)
    (src dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = BitVec 64)
    (encoded : (siteAt i).scalar = .LOAD (0, src, dst, false, 8))
    (pointer : ∀ u : Machine, u.regs = (prepared base i t).regs →
      (rX_bits src).run u = .ok address u)
    (writesValue : ∀ (u : Machine) (v : BitVec 64),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p base input output stop i t
      (writeAdvanced base i t r (registerType.symm ▸ word p s address)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable (MemStable.image same imageHere) writes safe
  let u := applyPeerWrites t writes
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before address loan).ordinary
  have unmasked := b.readUnmasked _ before address loan
  have aligned : address.toNat % 8 = 0 := by
    rcases loan with rfl | rfl
    · exact b.inputAligned
    · exact b.outputAligned
  have load := input_vmem_from_RAM status mode atStatus mp user translation
    ram aligned src (pointer _ (prepared_regs_peers base i t writes)) (BitVec.add_zero address) unmasked
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 := by
    intro w member j inside
    rcases loan with rfl | rfl
    · exact (safe w member).2.2.1 j inside
    · rw [b.contiguous j inside]
      exact Ne.symm ((safe w member).2.2.2.1 j inside)
  have bytes : mappedBytes (p.view (prepared base i u)) address 8 = word p s address := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
    rfl
  rw [bytes] at load
  have handler := execute_load (prepared base i u) src dst (word p s address) _ (writesValue _ _) load
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r (registerType.symm ▸ word p s address)) := by
    rw [encoded]
    exact handler
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

def selectedSite (earlier : Bool) : Fin 6 := if earlier then 3 else 4

def afterBranch (base : Address) (t : Machine) (earlier : Bool) : Machine :=
  if earlier then fallthrough base 2 t else jumpAdvanced base 2 t (sitePC base 4)

theorem closed_branch {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 2))
    (proposed current : Address) (x12 : t.regs.get? .x12 = some proposed)
    (x13 : t.regs.get? .x13 = some current) :
    ClosedSingle p base input output stop 2 t (afterBranch base t (decide (proposed < current))) := by
  intro writes permits
  obtain ⟨stable', image'⟩ := local_context stable loaded writes permits
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC base 2) := by simpa only [u, applyPeerWrites_regs] using pc
  have preparedPC : (prepared base 2 u).regs.get? .PC = some (sitePC base 2) := by
    simpa only [prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using pc'
  have x12' : (prepared base 2 u).regs.get? .x12 = some proposed := by
    simpa only [prepared, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC), u, applyPeerWrites_regs] using x12
  have x13' : (prepared base 2 u).regs.get? .x13 = some current := by
    simpa only [prepared, read_put_other _ _ _ _ (by decide : .x13 ≠ .nextPC), u, applyPeerWrites_regs] using x13
  have compressed := (b.profile (prepared base 2 u) (stable'.put .nextPC (sequentialTarget base 2) rfl)).1
  have target : sitePC base 2 + sign_extend (m := 64) (6 : BitVec 13) = sitePC base 4 := by
    change base + 4 + 6 = base + 10
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 4) 0 = 0#1 :=
    Libp2p.VarintLength.RISCV64.aligned_offset base b.even 10 (by decide)
  have effect := execute_bgeu (prepared base 2 u) (sitePC base 2) proposed current
    (.Regidx 12) (.Regidx 13) 6 (sitePC base 4) preparedPC (readX12 _ _ x12')
    (readX13 _ _ x13') target aligned compressed
  by_cases earlier : proposed < current
  · rw [if_pos earlier] at effect
    have step := actual_step b stable' image' 2 pc' (sequentialTarget base 2) effect (read_put _ _ _)
    simpa only [decide_eq_true earlier, afterBranch, if_true, u, observe_peers, fallthrough,
      prepared, put_peers] using step
  · rw [if_neg earlier] at effect
    have step := actual_step b stable' image' 2 pc' (sitePC base 4) effect (read_put _ _ _)
    simpa only [decide_eq_false earlier, afterBranch, Bool.false_eq_true, if_false, u, observe_peers, jumpAdvanced,
      prepared, put_peers] using step

end Libp2p.WakeAt.RISCV64
