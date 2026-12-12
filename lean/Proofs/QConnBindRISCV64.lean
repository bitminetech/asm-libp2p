import Proofs.QConnBindRISCV64Boundary
import Proofs.QConnBindRISCV64RAM
import Proofs.QConnBindRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.QConnBindRISCV64Interleavings

namespace Libp2p.QConnBind.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_addi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 21)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 21) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 21}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u) :
    Single c i t u := by
  obtain ⟨compressed, landing, multiply, _, subset⟩ := b.profile t stable
  obtain ⟨wide, lower, upper⟩ := stable.site_grants b i
  have outside : t.regs.get? .PC ≠ some c.stop := by
    rw [pc]
    intro h
    exact b.returnOutside _ (siteAt_mem i) (Option.some.inj h)
  exact ⟨pc, outside, fetch_site loaded b.even compressed (siteAt_mem i) pc wide lower upper,
    decoded_with_extensions t compressed landing multiply subset (siteAt_mem i), retired⟩

private theorem writeStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (different : .nextPC ≠ r)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) r v)) :
    Single c i t (writeAdvanced c.base i t r v) := by
  apply one b stable loaded pc
  apply retire_site (siteAt_mem i) (sitePC c.base i) (sequentialTarget c.base i) pc semantic
  change (put (prepared c.base i t) r v).regs.get? .nextPC = _
  rw [read_put_other _ _ _ _ different]
  exact read_put _ _ _

private theorem jumpStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) .nextPC target)) :
    Single c i t (jumpAdvanced c.base i t target) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) target pc semantic (read_put _ _ _)

def fallthrough (base : Address) (i : Fin 21) (t : Machine) : Machine :=
  put (prepared base i t) .PC (sequentialTarget base i)

private theorem fallStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (prepared c.base i t)) :
    Single c i t (fallthrough c.base i t) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) _ pc semantic (read_put _ _ _)

private theorem aligned_sum (a b : Address) (n : Nat) (divides : n ∣ 2^64)
    (ha : a.toNat % n = 0) (hb : b.toNat % n = 0) :
    (a + b).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, ha, hb]
  simp

private theorem readable_aligned {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) {address : Address} (readable : Readable c address 8) :
    address.toNat % 8 = 0 := by
  rcases readable.2 with rfl | rfl | rfl | rfl | rfl
  · exact b.inputAligned
  · exact aligned_sum _ _ 8 (by decide) b.inputAligned rfl
  · exact aligned_sum _ _ 8 (by decide) b.stateAligned rfl
  · exact aligned_sum _ _ 8 (by decide) b.stateAligned rfl
  · exact aligned_sum _ _ 8 (by decide) b.stateAligned rfl

theorem reader_byte {c : Call} {a : Address} (grant : Readable c a 8) (j : Nat) (hj : j < 8) :
    (∃ k < c.binding.extent, a + BitVec.ofNat 64 j = c.state + BitVec.ofNat 64 k) ∨
    (∃ k < bindingBytes, a + BitVec.ofNat 64 j = c.input + BitVec.ofNat 64 k) := by
  have header := c.binding.layout.connections.startAfterHeader
  have extent := c.binding.layout.connections.inState
  rcases grant.2 with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨j, by unfold bindingBytes; omega, rfl⟩
  · exact .inr ⟨8 + j, by unfold bindingBytes; omega, address_offset _ 8 j⟩
  · exact .inl ⟨1304 + j, by omega, address_offset _ 1304 j⟩
  · exact .inl ⟨1296 + j, by omega, address_offset _ 1296 j⟩
  · exact .inl ⟨1496 + j, by omega, address_offset _ 1496 j⟩

theorem handle_aligned {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s) :
    c.handleAddress.toNat % 8 = 0 := by
  apply aligned_sum _ _ 8 (by decide) b.stateAligned
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  exact (handle_fits c.binding.layout c.binding.inTable).2

theorem map_aligned {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    (within : c.binding.key < c.binding.geometry.count) :
    c.mapAddress.toNat % 4 = 0 := by
  have state : c.state.toNat % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd c.state.toNat (by decide : 4 ∣ 8), b.stateAligned]
  apply aligned_sum _ _ 4 (by decide) state
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
  exact (map_fits c.binding.layout within).2

open Libp2p.VarintLength.RISCV64
  (patchByte patchByte_commute applyPeerWrites patchWord_commute_peers mappedBytes_peers view_patch_peer put_patch_commute)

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

theorem prepared_regs_peers (base : Address) (i : Fin 21) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 21) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 21} {t u f : Machine} {events : List Observation}
    (one : ClosedSingle c p i t u) (rest : ClosedExecution c.base c.stop (PeerSafe c p) u events f) :
    ClosedExecution c.base c.stop (PeerSafe c p) t (observe c.base (siteAt i) t :: events) f :=
  .next one rest

private theorem peerContext {c : Call} {p : Placement} {s t : Machine}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) c.base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) c.base := by
  refine ⟨stable.trans (stable_peers p t writes (fun w m => (safe w m).1)), ?_⟩
  exact image_peers p t c.base writes imageHere (fun w m i hi => (safe w m).2.1 i (by
    have extent : image.length ≤ executableExtent := by decide +kernel
    omega))

private theorem Single.step {c : Call} {i : Fin 21} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ m : Machine, m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r v)) :
    ClosedSingle c p i t (writeAdvanced c.base i t r v) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have step := writeStep b stable' image' i pc' r v neq
    (handler (prepared c.base i u) (prepared_regs_peers c.base i t writes))
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

private theorem closedJump {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m .nextPC target)) :
    ClosedSingle c p i t (jumpAdvanced c.base i t target) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have step := jumpStep b stable' image' i pc' target
    (handler (prepared c.base i u) (stable'.put .nextPC _ rfl) (prepared_regs_peers c.base i t writes))
  simpa only [u, observe_peers, jumpAdvanced, finishAt, prepared, put_peers] using step.step

private theorem closedFall {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) m) :
    ClosedSingle c p i t (fallthrough c.base i t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have step := fallStep b stable' image' i pc'
    (handler (prepared c.base i u) (stable'.put .nextPC _ rfl) (prepared_regs_peers c.base i t writes))
  simpa only [u, observe_peers, fallthrough, prepared, put_peers] using step.step

private theorem closedLoad {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (disp : BitVec 12) (src dst : regidx) (r : Register) (different : .nextPC ≠ r)
    (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (sum : pointer + sign_extend (m := 64) disp = address)
    (grant : Readable c address 8) (value : Address) (data : word p t address = value)
    (rValue : RegisterType r)
    (readReg : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m r rValue)) :
    ClosedSingle c p i t (writeAdvanced c.base i t r rValue) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  let m := prepared c.base i u
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have stableM := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have physical := (b.read m stableM address 8 grant).ordinary
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := b.dataProfile m stableM
  have access := input_vmem_from_RAM status mode atStatus mp user trans physical
    (readable_aligned b grant) src (readReg m (prepared_regs_peers c.base i t writes))
    sum (b.readUnmasked m stableM address 8 grant)
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    by
      intro w member j hj
      rcases reader_byte grant j hj with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
      · rw [same]
        exact (safe w member).2.2.2.2.2.1 k hk
      · rw [same]
        exact (safe w member).2.2.2.2.2.2 k hk
  have cell : mappedBytes (p.view m) address 8 = value := by
    change mappedBytes (p.view u) address 8 = _
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart]
    exact data
  rw [cell] at access
  have effect := execute_load m disp src dst value _ (writeReg m) access
  have semantics : (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r rValue) := by
    rw [shape]
    exact effect
  have step := writeStep b stable' image' i pc' r rValue different semantics
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

set_option linter.unusedSimpArgs false in
private theorem output_vmem {s : Machine} {pointer address physical value : Address} {dst : regidx} (disp : BitVec 12)
    (effective : pointer + sign_extend (m := 64) disp = address)
    (ram : VarintLength.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (read : (rX_bits dst).run s = .ok pointer s) :
    (vmem_write dst (sign_extend (m := 64) disp) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  have unmasked := ram.unmasked
  have writes := VarintLength.RISCV64.virtualWordWrite ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem closedHandle {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 21) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (pointer : Address) (effective : pointer + sign_extend (m := 64) disp = c.handleAddress)
    (value : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok pointer m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok value m) :
    ClosedSingle c p i t (storedHandle c.base (p.physical c.handleAddress) value i t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let w := applyPeerWrites t writes
  let before := prepared c.base i w
  have stableBefore := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have beforeRegs := prepared_regs_peers c.base i t writes
  have write := output_vmem (value := value) disp effective (b.writeHandle before stableBefore)
    (handle_aligned b) (readDst before beforeRegs)
  have storeEffect := execute_store_value before _ value src dst disp (readVal before beforeRegs) write
  have effect : (executeScalar (siteAt i).scalar).run before =
      .ok (.Retire_Success ()) (patchWord before (p.physical c.handleAddress) value) := by
    rw [shape]
    exact storeEffect
  have pc' : w.regs.get? .PC = some (sitePC c.base i) := by
    simpa only [w, applyPeerWrites_regs] using pc
  have each := retire_site (siteAt_mem i) (sitePC c.base i) (sequentialTarget c.base i) pc'
    effect (read_put _ _ _)
  have step := (one b stable' image' pc' each).step
  have apart : ∀ z ∈ writes, ∀ j < 8, z.1 ≠ p.physical c.handleAddress + BitVec.ofNat 64 j :=
    fun z member => (safe z member).2.2.1
  simpa only [w, before, observe_peers, storedHandle, prepared, put_peers,
    patchWord_commute_peers _ _ _ writes apart] using step

private theorem written_registers (s : Machine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := rfl

private theorem imageAfterWrite {p : Placement} {base : Address} {t : Machine}
    (i : Fin 21) (r : Register) (v : RegisterType r)
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base i t r v)) base :=
  MemStable.image (s := t) (t := writeAdvanced base i t r v) rfl loaded

private theorem readAdvancedSame (base : Address) (i : Fin 21) (t : Machine)
    (r : Register) (v : RegisterType r) (npc : .PC ≠ r) :
    (writeAdvanced base i t r v).regs.get? r = some v := by
  simp only [writeAdvanced, finishAt, read_put_other _ _ _ _ (Ne.symm npc), read_put]

private theorem readAdvancedOther (base : Address) (i : Fin 21) (t : Machine)
    (dst r : Register) (v : RegisterType dst) (npc : .PC ≠ r)
    (nnext : .nextPC ≠ r) (ndst : dst ≠ r) :
    (writeAdvanced base i t dst v).regs.get? r = t.regs.get? r := by
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (Ne.symm npc),
    read_put_other _ _ _ _ (Ne.symm nnext), read_put_other _ _ _ _ (Ne.symm ndst)]

private theorem readStoredHandle (base physical value : Address) (i : Fin 21) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (storedHandle base physical value i t).regs.get? r = t.regs.get? r := by
  simp only [storedHandle, written_registers, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]

private theorem readJumped (base : Address) (i : Fin 21) (t : Machine) (target : Address)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  simp only [jumpAdvanced, finishAt, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]


/-- An output word commutes with every peer byte write outside that word. -/
theorem patchU32_commute_peer (s : Machine) (physical peer : Address) (value : BitVec 32) (byte : BitVec 8)
    (apart : ∀ i < 4, peer ≠ physical + BitVec.ofNat 64 i) :
    patchU32 (patchByte s peer byte) physical value = patchByte (patchU32 s physical value) peer byte := by
  have fold (indices : List Nat) (bound : ∀ i ∈ indices, i < 4) (state : Machine) :
      indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) (patchByte state peer byte) =
      patchByte (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state) peer byte := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [patchByte_commute state peer (physical + BitVec.ofNat 64 i) byte _
        (apart i (bound i (by simp)))]
      exact ih (by intro j hj; exact bound j (by simp [hj])) _
  exact fold (List.range 4) (by intro i hi; simpa using hi) s

set_option maxHeartbeats 4000000 in
/-- Any finite disjoint peer-write sequence commutes with the output store. -/
theorem patchU32_commute_peers (s : Machine) (physical : Address) (value : BitVec 32)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 4, w.1 ≠ physical + BitVec.ofNat 64 i) :
    patchU32 (applyPeerWrites s writes) physical value =
      applyPeerWrites (patchU32 s physical value) writes := by
  induction writes generalizing s with
  | nil => simp only [applyPeerWrites, List.foldl_nil]
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < 4, v.1 ≠ physical + BitVec.ofNat 64 i := by
      intro v mem; exact apart v (by simp [mem])
    change patchU32 (applyPeerWrites (patchByte s w.1 w.2) rest) physical value =
      applyPeerWrites (patchByte (patchU32 s physical value) w.1 w.2) rest
    rw [ih _ tail, patchU32_commute_peer s physical w.1 value w.2 head]


private theorem closedMap {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 18))
    (within : c.binding.key < c.binding.geometry.count)
    (value : Address) (low : value.setWidth 32 = BitVec.ofNat 32 c.binding.index)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base 18 t).regs →
      (rX_bits (.Regidx 14)).run m = .ok c.mapAddress m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base 18 t).regs →
      (rX_bits (.Regidx 13)).run m = .ok value m) :
    ClosedSingle c p 18 t
      (storedMap c.base (p.physical c.mapAddress) (BitVec.ofNat 32 c.binding.index) 18 t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let w := applyPeerWrites t writes
  let before := prepared c.base 18 w
  have stableBefore := stable'.put .nextPC (sequentialTarget c.base 18) rfl
  have beforeRegs := prepared_regs_peers c.base 18 t writes
  have write := vmem_write_U32 (.Regidx 14) (value.setWidth 32)
    (b.writeMap before stableBefore within) (map_aligned b within) (readDst before beforeRegs)
  have storeEffect := execute_store_U32 before _ value (.Regidx 13) (.Regidx 14)
    (readVal before beforeRegs) write
  rw [low] at storeEffect
  have effect : (executeScalar (siteAt 18).scalar).run before =
      .ok (.Retire_Success ()) (patchU32 before (p.physical c.mapAddress) (BitVec.ofNat 32 c.binding.index)) :=
    storeEffect
  have pc' : w.regs.get? .PC = some (sitePC c.base 18) := by
    simpa only [w, applyPeerWrites_regs] using pc
  have each := retire_site (siteAt_mem 18) (sitePC c.base 18) (sequentialTarget c.base 18) pc'
    effect (read_put _ _ _)
  have step := (one b stable' image' pc' each).step
  have apart : ∀ z ∈ writes, ∀ j < 4, z.1 ≠ p.physical c.mapAddress + BitVec.ofNat 64 j :=
    fun z member => (safe z member).2.2.2.1
  simpa only [w, before, observe_peers, storedMap, prepared, put_peers,
    patchU32_commute_peers _ _ _ writes apart] using step

theorem read_after_handle {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) {a : Address} (grant : Readable c a 8) (value : Address) :
    word p (patchWord t (p.physical c.handleAddress) value) a = word p t a := by
  have byte (i : Nat) (fit : i < 8) :
      (p.view (patchWord t (p.physical c.handleAddress) value)).byteAt (a + BitVec.ofNat 64 i) =
        (p.view t).byteAt (a + BitVec.ofNat 64 i) := by
    unfold Placement.view
    change ((patchWord t (p.physical c.handleAddress) value).mem[
      (p.physical (a + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [patchWord_outside _ _ _ _ (b.separateHandleRead a grant i fit)]
    rfl
  unfold word
  have bytes : ∀ n ≤ 8, ∀ j, j + n ≤ 8 →
      mappedBytes (p.view (patchWord t (p.physical c.handleAddress) value))
          (a + BitVec.ofNat 64 j) n =
        mappedBytes (p.view t) (a + BitVec.ofNat 64 j) n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bounded j inside
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => simpa only [mappedBytes] using byte j (by omega)
        | succ n =>
          simp only [mappedBytes]
          rw [byte j (by omega), show 1#64 = BitVec.ofNat 64 1 from rfl, address_offset]
          rw [ih (n + 1) (by omega) (by omega) (j + 1) (by omega)]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using bytes 8 (by decide) 0 (by decide)


private theorem pc_after {base : Address} (i j : Fin 21) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem lastTwo {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 19)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) t [expectedEvent c 19, expectedEvent c 20] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let zeroed := writeAdvanced c.base 19 t .x10 0#64
  have zeroStep : ClosedSingle c p 19 t zeroed := by
    apply closedWrite b stable loaded 19 pc .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stableZero := stable_write stable c.base 19 .x10 0 (by decide)
  have imageZero : ImageMapped (p.view zeroed) c.base := imageAfterWrite 19 .x10 0 loaded
  have pc20 : zeroed.regs.get? .PC = some (sitePC c.base 20) := pc_after 19 20 t .x10 0 (by decide)
  let final := jumpAdvanced c.base 20 zeroed c.stop
  have returnStep : ClosedSingle c p 20 zeroed final := by
    apply closedJump b stableZero imageZero 20 pc20 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 20) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 20)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2.1⟩
  refine ⟨final, zeroStep.cons (returnStep.cons (.done final (read_put _ _ _))),
    stable_branch stableZero c.base 20 c.stop, ?_, rfl⟩
  rw [show final = jumpAdvanced c.base 20 zeroed c.stop from rfl, readJumped _ _ _ _ _ (by decide) (by decide)]
  exact readAdvancedSame _ _ _ _ _ (by decide)

private theorem storedHandleMemory (base physical value : Address) (i : Fin 21) (t : Machine) :
    (storedHandle base physical value i t).mem = (patchWord t physical value).mem :=
  patchWord_mem_congr _ _ _ _ rfl

private theorem patchU32_mem_congr (s t : Machine) (physical : Address) (value : BitVec 32)
    (same : s.mem = t.mem) : (patchU32 s physical value).mem = (patchU32 t physical value).mem := by
  unfold patchU32
  generalize hx : List.range 4 = indices
  clear hx
  induction indices generalizing s t with
  | nil => exact same
  | cons head tail ih =>
    simp only [List.foldl_cons]
    apply ih
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

private theorem storedMapMemory (base physical : Address) (value : BitVec 32) (i : Fin 21) (t : Machine) :
    (storedMap base physical value i t).mem = (patchU32 t physical value).mem :=
  patchU32_mem_congr _ _ _ _ rfl

private theorem handleSum (c : Call) :
    c.state + BitVec.ofNat 64 c.binding.slot + 1664#64 = c.handleAddress :=
  c.binding.handleAddress c.state

private theorem mapSum (c : Call) :
    BitVec.ofNat 64 c.binding.map + c.state + (BitVec.ofNat 64 c.binding.key <<< (2 : Nat)) = c.mapAddress := by
  rw [BitVec.add_comm (BitVec.ofNat 64 c.binding.map), BitVec.shiftLeft_eq_mul_twoPow]
  exact c.binding.mapAddress c.state


private theorem readR10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known


private theorem readR11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known


private theorem readR12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known


private theorem readR13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known


private theorem readR14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known


set_option maxHeartbeats 18000000 in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
  let handle := c.binding.handle
  let slot := BitVec.ofNat 64 c.binding.slot
  let conn := c.state + slot
  let shifted := handle <<< (32 : Nat)
  let key := BitVec.ofNat 64 c.binding.key
  let count := BitVec.ofNat 64 c.binding.geometry.count
  let start := BitVec.ofNat 64 c.binding.geometry.start
  let delta := slot - start
  let units := delta >>> (4 : Nat)
  let upper := 0xffffffffd8fd9000#64
  let inverse := 0xffffffffd8fd8fd9#64
  let product := units * inverse
  let map := BitVec.ofNat 64 c.binding.map
  let mapping := map + c.state
  let disp := key <<< (2 : Nat)
  let address := c.mapAddress
  let index := BitVec.ofNat 32 c.binding.index
  have keyShift : shifted >>> (32 : Nat) = key := (narrowByShift handle).trans c.binding.keyWord
  have stable0 := Stable.refl p s
  have image0 := loaded
  obtain ⟨t1, state1⟩ : ∃ t, t = writeAdvanced c.base 0 s .x12 handle := ⟨_, rfl⟩
  have step0 : ClosedSingle c p 0 s t1 := by
    rw [state1]
    have grant : Readable c c.input 8 := ⟨rfl, .inl rfl⟩
    apply closedLoad b stable0 image0 0 pc0 0 (.Regidx 11) (.Regidx 12) .x12
      (by decide) rfl c.input c.input (BitVec.add_zero _) grant handle
      (b.handleWord) handle
    · intro m regs
      exact readR11 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)] using b.initialInput)
    · intro m
      rfl
  have event0 : observe c.base (siteAt 0) s = expectedEvent c 0 := by
    change Observation.mk _ _ ((s.regs.get? .x11).map fun ptr => (false, ptr, 8)) = _
    rw [b.initialInput]
    rfl
  have stable1 : Stable p s t1 := by
    rw [state1]
    exact stable_write stable0 c.base 0 .x12 handle (by decide)
  have image1 : ImageMapped (p.view t1) c.base := by
    rw [state1]
    exact imageAfterWrite (p := p) (t := s) 0 .x12 handle image0
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [state1]
    exact pc_after 0 1 s .x12 handle (by decide)
  have mem1 : t1.mem = s.mem := by
    rw [state1]
    exact rfl
  have reg1_10 : t1.regs.get? .x10 = some c.state := by rw [state1]; exact (readAdvancedOther c.base 0 s .x12 .x10 handle (by decide) (by decide) (by decide)).trans b.initialState
  have reg1_11 : t1.regs.get? .x11 = some c.input := by rw [state1]; exact (readAdvancedOther c.base 0 s .x12 .x11 handle (by decide) (by decide) (by decide)).trans b.initialInput
  have reg1_12 : t1.regs.get? .x12 = some handle := by rw [state1]; exact readAdvancedSame c.base 0 s .x12 handle (by decide)
  obtain ⟨t2, state2⟩ : ∃ t, t = writeAdvanced c.base 1 t1 .x13 slot := ⟨_, rfl⟩
  have step1 : ClosedSingle c p 1 t1 t2 := by
    rw [state2]
    have grant : Readable c (c.input + 8#64) 8 := ⟨rfl, .inr (.inl rfl)⟩
    apply closedLoad b stable1 image1 1 pc1 8 (.Regidx 11) (.Regidx 13) .x13
      (by decide) rfl c.input (c.input + 8#64) rfl grant slot
      (by
        unfold word Placement.view
        rw [mem1]
        exact b.slotWord) slot
    · intro m regs
      exact readR11 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)] using reg1_11)
    · intro m
      rfl
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x11).map fun ptr => (false, ptr + 8#64, 8)) = _
    rw [reg1_11]
    rfl
  have stable2 : Stable p s t2 := by
    rw [state2]
    exact stable_write stable1 c.base 1 .x13 slot (by decide)
  have image2 : ImageMapped (p.view t2) c.base := by
    rw [state2]
    exact imageAfterWrite (p := p) (t := t1) 1 .x13 slot image1
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [state2]
    exact pc_after 1 2 t1 .x13 slot (by decide)
  have mem2 : t2.mem = s.mem := by
    rw [state2]
    exact mem1
  have reg2_10 : t2.regs.get? .x10 = some c.state := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x10 slot (by decide) (by decide) (by decide)).trans reg1_10
  have reg2_11 : t2.regs.get? .x11 = some c.input := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x11 slot (by decide) (by decide) (by decide)).trans reg1_11
  have reg2_12 : t2.regs.get? .x12 = some handle := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x12 slot (by decide) (by decide) (by decide)).trans reg1_12
  have reg2_13 : t2.regs.get? .x13 = some slot := by rw [state2]; exact readAdvancedSame c.base 1 t1 .x13 slot (by decide)
  obtain ⟨t3, state3⟩ : ∃ t, t = writeAdvanced c.base 2 t2 .x14 conn := ⟨_, rfl⟩
  have step2 : ClosedSingle c p 2 t2 t3 := by
    rw [state3]
    apply closedWrite b stable2 image2 2 pc2 .x14 conn (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_add (x := c.state) (y := slot)
    · exact readR10 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)] using reg2_10)
    · exact readR13 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)] using reg2_13)
    · rfl
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := rfl
  have stable3 : Stable p s t3 := by
    rw [state3]
    exact stable_write stable2 c.base 2 .x14 conn (by decide)
  have image3 : ImageMapped (p.view t3) c.base := by
    rw [state3]
    exact imageAfterWrite (p := p) (t := t2) 2 .x14 conn image2
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [state3]
    exact pc_after 2 3 t2 .x14 conn (by decide)
  have mem3 : t3.mem = s.mem := by
    rw [state3]
    exact mem2
  have reg3_10 : t3.regs.get? .x10 = some c.state := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x14 .x10 conn (by decide) (by decide) (by decide)).trans reg2_10
  have reg3_11 : t3.regs.get? .x11 = some c.input := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x14 .x11 conn (by decide) (by decide) (by decide)).trans reg2_11
  have reg3_12 : t3.regs.get? .x12 = some handle := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x14 .x12 conn (by decide) (by decide) (by decide)).trans reg2_12
  have reg3_13 : t3.regs.get? .x13 = some slot := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x14 .x13 conn (by decide) (by decide) (by decide)).trans reg2_13
  have reg3_14 : t3.regs.get? .x14 = some conn := by rw [state3]; exact readAdvancedSame c.base 2 t2 .x14 conn (by decide)
  obtain ⟨t4, state4⟩ : ∃ t, t = storedHandle c.base (p.physical c.handleAddress) handle 3 t3 := ⟨_, rfl⟩
  have step3 : ClosedSingle c p 3 t3 t4 := by
    rw [state4]
    apply closedHandle b stable3 image3 3 pc3 (.Regidx 12) (.Regidx 14) 1664 rfl
      conn (handleSum c) handle
    · intro m regs
      exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg3_14)
    · intro m regs
      exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg3_12)
  have stable4 : Stable p s t4 := by
    rw [state4]
    exact (stable_patch_handle b (stable3.put .nextPC _ rfl) handle).put .PC _ rfl
  have image4 : ImageMapped (p.view t4) c.base := by
    rw [state4]
    exact image_patched_handle b image3 handle
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [state4, ← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  have mem4 : t4.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
    rw [state4, storedHandleMemory]
    exact patchWord_mem_congr _ _ _ _ mem3
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := by
    change Observation.mk _ _ ((t3.regs.get? .x14).map fun ptr => (true, ptr + 1664#64, 8)) = _
    rw [reg3_14]
    change Observation.mk _ _ (some (true, conn + 1664#64, 8)) = _
    rw [show conn + 1664#64 = c.handleAddress from handleSum c]
    rfl
  have reg4_10 : t4.regs.get? .x10 = some c.state := by rw [state4]; exact (readStoredHandle c.base _ handle 3 t3 .x10 (by decide) (by decide)).trans reg3_10
  have reg4_11 : t4.regs.get? .x11 = some c.input := by rw [state4]; exact (readStoredHandle c.base _ handle 3 t3 .x11 (by decide) (by decide)).trans reg3_11
  have reg4_12 : t4.regs.get? .x12 = some handle := by rw [state4]; exact (readStoredHandle c.base _ handle 3 t3 .x12 (by decide) (by decide)).trans reg3_12
  have reg4_13 : t4.regs.get? .x13 = some slot := by rw [state4]; exact (readStoredHandle c.base _ handle 3 t3 .x13 (by decide) (by decide)).trans reg3_13
  have reg4_14 : t4.regs.get? .x14 = some conn := by rw [state4]; exact (readStoredHandle c.base _ handle 3 t3 .x14 (by decide) (by decide)).trans reg3_14
  obtain ⟨t5, state5⟩ : ∃ t, t = writeAdvanced c.base 4 t4 .x12 shifted := ⟨_, rfl⟩
  have step4 : ClosedSingle c p 4 t4 t5 := by
    rw [state5]
    apply closedWrite b stable4 image4 4 pc4 .x12 shifted (by decide)
    intro m regs
    apply shift_left (x := handle)
    · exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg4_12)
    · rfl
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have stable5 : Stable p s t5 := by
    rw [state5]
    exact stable_write stable4 c.base 4 .x12 shifted (by decide)
  have image5 : ImageMapped (p.view t5) c.base := by
    rw [state5]
    exact imageAfterWrite (p := p) (t := t4) 4 .x12 shifted image4
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [state5]
    exact pc_after 4 5 t4 .x12 shifted (by decide)
  have mem5 : t5.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
    rw [state5]
    exact mem4
  have reg5_10 : t5.regs.get? .x10 = some c.state := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x12 .x10 shifted (by decide) (by decide) (by decide)).trans reg4_10
  have reg5_11 : t5.regs.get? .x11 = some c.input := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x12 .x11 shifted (by decide) (by decide) (by decide)).trans reg4_11
  have reg5_12 : t5.regs.get? .x12 = some shifted := by rw [state5]; exact readAdvancedSame c.base 4 t4 .x12 shifted (by decide)
  have reg5_13 : t5.regs.get? .x13 = some slot := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x12 .x13 shifted (by decide) (by decide) (by decide)).trans reg4_13
  have reg5_14 : t5.regs.get? .x14 = some conn := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x12 .x14 shifted (by decide) (by decide) (by decide)).trans reg4_14
  obtain ⟨t6, state6⟩ : ∃ t, t = writeAdvanced c.base 5 t5 .x12 key := ⟨_, rfl⟩
  have step5 : ClosedSingle c p 5 t5 t6 := by
    rw [state6]
    apply closedWrite b stable5 image5 5 pc5 .x12 key (by decide)
    intro m regs
    apply shift_right (x := shifted)
    · exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg5_12)
    · change (wX_bits (.Regidx 12) (shifted >>> (32 : Nat))).run m = _
      rw [keyShift]
      rfl
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
  have stable6 : Stable p s t6 := by
    rw [state6]
    exact stable_write stable5 c.base 5 .x12 key (by decide)
  have image6 : ImageMapped (p.view t6) c.base := by
    rw [state6]
    exact imageAfterWrite (p := p) (t := t5) 5 .x12 key image5
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [state6]
    exact pc_after 5 6 t5 .x12 key (by decide)
  have mem6 : t6.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
    rw [state6]
    exact mem5
  have reg6_10 : t6.regs.get? .x10 = some c.state := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x12 .x10 key (by decide) (by decide) (by decide)).trans reg5_10
  have reg6_11 : t6.regs.get? .x11 = some c.input := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x12 .x11 key (by decide) (by decide) (by decide)).trans reg5_11
  have reg6_12 : t6.regs.get? .x12 = some key := by rw [state6]; exact readAdvancedSame c.base 5 t5 .x12 key (by decide)
  have reg6_13 : t6.regs.get? .x13 = some slot := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x12 .x13 key (by decide) (by decide) (by decide)).trans reg5_13
  have reg6_14 : t6.regs.get? .x14 = some conn := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x12 .x14 key (by decide) (by decide) (by decide)).trans reg5_14
  obtain ⟨t7, state7⟩ : ∃ t, t = writeAdvanced c.base 6 t6 .x14 count := ⟨_, rfl⟩
  have step6 : ClosedSingle c p 6 t6 t7 := by
    rw [state7]
    have grant : Readable c c.countAddress 8 := ⟨rfl, .inr (.inr (.inl rfl))⟩
    apply closedLoad b stable6 image6 6 pc6 1304 (.Regidx 10) (.Regidx 14) .x14
      (by decide) rfl c.state c.countAddress rfl grant count
      (by
        have same : word p t6 c.countAddress = word p (patchWord s (p.physical c.handleAddress) handle) c.countAddress := by
          unfold word Placement.view
          rw [mem6]
        exact same.trans ((read_after_handle b grant handle).trans b.countWord)) count
    · intro m regs
      exact readR10 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)] using reg6_10)
    · intro m
      rfl
  have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := by
    change Observation.mk _ _ ((t6.regs.get? .x10).map fun ptr => (false, ptr + 1304#64, 8)) = _
    rw [reg6_10]
    rfl
  have stable7 : Stable p s t7 := by
    rw [state7]
    exact stable_write stable6 c.base 6 .x14 count (by decide)
  have image7 : ImageMapped (p.view t7) c.base := by
    rw [state7]
    exact imageAfterWrite (p := p) (t := t6) 6 .x14 count image6
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [state7]
    exact pc_after 6 7 t6 .x14 count (by decide)
  have mem7 : t7.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
    rw [state7]
    exact mem6
  have reg7_10 : t7.regs.get? .x10 = some c.state := by rw [state7]; exact (readAdvancedOther c.base 6 t6 .x14 .x10 count (by decide) (by decide) (by decide)).trans reg6_10
  have reg7_11 : t7.regs.get? .x11 = some c.input := by rw [state7]; exact (readAdvancedOther c.base 6 t6 .x14 .x11 count (by decide) (by decide) (by decide)).trans reg6_11
  have reg7_12 : t7.regs.get? .x12 = some key := by rw [state7]; exact (readAdvancedOther c.base 6 t6 .x14 .x12 count (by decide) (by decide) (by decide)).trans reg6_12
  have reg7_13 : t7.regs.get? .x13 = some slot := by rw [state7]; exact (readAdvancedOther c.base 6 t6 .x14 .x13 count (by decide) (by decide) (by decide)).trans reg6_13
  have reg7_14 : t7.regs.get? .x14 = some count := by rw [state7]; exact readAdvancedSame c.base 6 t6 .x14 count (by decide)
  have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := rfl
  have branch (m : Machine) (stable : Stable p s m) (regs : m.regs = (prepared c.base 7 t7).regs) :
      (executeScalar (siteAt 7).scalar).run m =
        .ok (.Retire_Success ()) (if c.binding.key < c.binding.geometry.count then m else put m .nextPC (sitePC c.base 19)) := by
    have atPC : m.regs.get? .PC = some (sitePC c.base 7) := by
      rw [regs]
      simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)] using pc7
    have keyRead : (rX_bits (.Regidx 12)).run m = .ok key m := by
      exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg7_12)
    have countRead : (rX_bits (.Regidx 14)).run m = .ok count m := by
      exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg7_14)
    have target : sitePC c.base 7 + sign_extend (m := 64) (36#13) = sitePC c.base 19 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    have jump := execute_bgeu m _ key count (.Regidx 12) (.Regidx 14) 36 _ atPC keyRead countRead target
      (aligned_offset c.base b.even 56 (by decide)) (b.profile m stable).1
    have equivalence : key.toNat < count.toNat ↔ c.binding.key < c.binding.geometry.count := c.binding.compareKey
    by_cases h : c.binding.key < c.binding.geometry.count
    · rw [if_pos (equivalence.mpr h)] at jump
      simpa only [if_pos h] using jump
    · rw [if_neg (fun h' => h (equivalence.mp h'))] at jump
      simpa only [if_neg h] using jump
  by_cases within : c.binding.key < c.binding.geometry.count

  · have patchEnabled : c.binding.writesMap = true := by simp [Binding.writesMap, within]
    have run : ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c).map (expectedEvent c)) f ∧
        Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
      obtain ⟨t8, state8⟩ : ∃ t, t = fallthrough c.base 7 t7 := ⟨_, rfl⟩
      have step7 : ClosedSingle c p 7 t7 t8 := by
        rw [state8]
        apply closedFall b stable7 image7 7 pc7
        intro m stable regs
        simpa only [within, if_true] using branch m stable regs
      have stable8 : Stable p s t8 := by
        rw [state8]
        exact stable_fallthrough stable7 c.base 7
      have image8 : ImageMapped (p.view t8) c.base := by rw [state8]; exact image7
      have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
        rw [state8, ← next_pc c.base 7 8 (by decide)]
        exact read_put _ _ _
      have mem8 : t8.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by rw [state8]; exact mem7
      have reg8_10 : t8.regs.get? .x10 = some c.state := by rw [state8]; simp only [fallthrough, finishAt, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC), read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]; exact reg7_10
      have reg8_11 : t8.regs.get? .x11 = some c.input := by rw [state8]; simp only [fallthrough, finishAt, prepared, read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC), read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]; exact reg7_11
      have reg8_12 : t8.regs.get? .x12 = some key := by rw [state8]; simp only [fallthrough, finishAt, prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC), read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)]; exact reg7_12
      have reg8_13 : t8.regs.get? .x13 = some slot := by rw [state8]; simp only [fallthrough, finishAt, prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .PC), read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)]; exact reg7_13
      have reg8_14 : t8.regs.get? .x14 = some count := by rw [state8]; simp only [fallthrough, finishAt, prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .PC), read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)]; exact reg7_14
      obtain ⟨t9, state9⟩ : ∃ t, t = writeAdvanced c.base 8 t8 .x14 start := ⟨_, rfl⟩
      have step8 : ClosedSingle c p 8 t8 t9 := by
        rw [state9]
        have grant : Readable c c.startAddress 8 := ⟨rfl, .inr (.inr (.inr (.inl rfl)))⟩
        apply closedLoad b stable8 image8 8 pc8 1296 (.Regidx 10) (.Regidx 14) .x14
          (by decide) rfl c.state c.startAddress rfl grant start
          (by
            have same : word p t8 c.startAddress = word p (patchWord s (p.physical c.handleAddress) handle) c.startAddress := by
              unfold word Placement.view
              rw [mem8]
            exact same.trans ((read_after_handle b grant handle).trans b.startWord)) start
        · intro m regs
          exact readR10 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)] using reg8_10)
        · intro m
          rfl
      have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := by
        change Observation.mk _ _ ((t8.regs.get? .x10).map fun ptr => (false, ptr + 1296#64, 8)) = _
        rw [reg8_10]
        rfl
      have stable9 : Stable p s t9 := by
        rw [state9]
        exact stable_write stable8 c.base 8 .x14 start (by decide)
      have image9 : ImageMapped (p.view t9) c.base := by
        rw [state9]
        exact imageAfterWrite (p := p) (t := t8) 8 .x14 start image8
      have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
        rw [state9]
        exact pc_after 8 9 t8 .x14 start (by decide)
      have mem9 : t9.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state9]
        exact mem8
      have reg9_10 : t9.regs.get? .x10 = some c.state := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x14 .x10 start (by decide) (by decide) (by decide)).trans reg8_10
      have reg9_11 : t9.regs.get? .x11 = some c.input := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x14 .x11 start (by decide) (by decide) (by decide)).trans reg8_11
      have reg9_12 : t9.regs.get? .x12 = some key := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x14 .x12 start (by decide) (by decide) (by decide)).trans reg8_12
      have reg9_13 : t9.regs.get? .x13 = some slot := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x14 .x13 start (by decide) (by decide) (by decide)).trans reg8_13
      have reg9_14 : t9.regs.get? .x14 = some start := by rw [state9]; exact readAdvancedSame c.base 8 t8 .x14 start (by decide)
      obtain ⟨t10, state10⟩ : ∃ t, t = writeAdvanced c.base 9 t9 .x13 delta := ⟨_, rfl⟩
      have step9 : ClosedSingle c p 9 t9 t10 := by
        rw [state10]
        apply closedWrite b stable9 image9 9 pc9 .x13 delta (by decide)
        intro m regs
        apply Libp2p.ShellRoom.RISCV64.execute_sub (x := slot) (y := start)
        · exact readR13 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)] using reg9_13)
        · exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg9_14)
        · rfl
      have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := rfl
      have stable10 : Stable p s t10 := by
        rw [state10]
        exact stable_write stable9 c.base 9 .x13 delta (by decide)
      have image10 : ImageMapped (p.view t10) c.base := by
        rw [state10]
        exact imageAfterWrite (p := p) (t := t9) 9 .x13 delta image9
      have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
        rw [state10]
        exact pc_after 9 10 t9 .x13 delta (by decide)
      have mem10 : t10.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state10]
        exact mem9
      have reg10_10 : t10.regs.get? .x10 = some c.state := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x13 .x10 delta (by decide) (by decide) (by decide)).trans reg9_10
      have reg10_11 : t10.regs.get? .x11 = some c.input := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x13 .x11 delta (by decide) (by decide) (by decide)).trans reg9_11
      have reg10_12 : t10.regs.get? .x12 = some key := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x13 .x12 delta (by decide) (by decide) (by decide)).trans reg9_12
      have reg10_13 : t10.regs.get? .x13 = some delta := by rw [state10]; exact readAdvancedSame c.base 9 t9 .x13 delta (by decide)
      have reg10_14 : t10.regs.get? .x14 = some start := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x13 .x14 delta (by decide) (by decide) (by decide)).trans reg9_14
      obtain ⟨t11, state11⟩ : ∃ t, t = writeAdvanced c.base 10 t10 .x13 units := ⟨_, rfl⟩
      have step10 : ClosedSingle c p 10 t10 t11 := by
        rw [state11]
        apply closedWrite b stable10 image10 10 pc10 .x13 units (by decide)
        intro m regs
        apply shift_right (x := delta)
        · exact readR13 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)] using reg10_13)
        · rfl
      have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := rfl
      have stable11 : Stable p s t11 := by
        rw [state11]
        exact stable_write stable10 c.base 10 .x13 units (by decide)
      have image11 : ImageMapped (p.view t11) c.base := by
        rw [state11]
        exact imageAfterWrite (p := p) (t := t10) 10 .x13 units image10
      have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
        rw [state11]
        exact pc_after 10 11 t10 .x13 units (by decide)
      have mem11 : t11.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state11]
        exact mem10
      have reg11_10 : t11.regs.get? .x10 = some c.state := by rw [state11]; exact (readAdvancedOther c.base 10 t10 .x13 .x10 units (by decide) (by decide) (by decide)).trans reg10_10
      have reg11_11 : t11.regs.get? .x11 = some c.input := by rw [state11]; exact (readAdvancedOther c.base 10 t10 .x13 .x11 units (by decide) (by decide) (by decide)).trans reg10_11
      have reg11_12 : t11.regs.get? .x12 = some key := by rw [state11]; exact (readAdvancedOther c.base 10 t10 .x13 .x12 units (by decide) (by decide) (by decide)).trans reg10_12
      have reg11_13 : t11.regs.get? .x13 = some units := by rw [state11]; exact readAdvancedSame c.base 10 t10 .x13 units (by decide)
      have reg11_14 : t11.regs.get? .x14 = some start := by rw [state11]; exact (readAdvancedOther c.base 10 t10 .x13 .x14 units (by decide) (by decide) (by decide)).trans reg10_14
      obtain ⟨t12, state12⟩ : ∃ t, t = writeAdvanced c.base 11 t11 .x14 upper := ⟨_, rfl⟩
      have step11 : ClosedSingle c p 11 t11 t12 := by
        rw [state12]
        apply closedWrite b stable11 image11 11 pc11 .x14 upper (by decide)
        intro m regs
        apply Libp2p.ShellSize.RISCV64.execute_lui
        · rfl
      have event11 : observe c.base (siteAt 11) t11 = expectedEvent c 11 := rfl
      have stable12 : Stable p s t12 := by
        rw [state12]
        exact stable_write stable11 c.base 11 .x14 upper (by decide)
      have image12 : ImageMapped (p.view t12) c.base := by
        rw [state12]
        exact imageAfterWrite (p := p) (t := t11) 11 .x14 upper image11
      have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by
        rw [state12]
        exact pc_after 11 12 t11 .x14 upper (by decide)
      have mem12 : t12.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state12]
        exact mem11
      have reg12_10 : t12.regs.get? .x10 = some c.state := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x14 .x10 upper (by decide) (by decide) (by decide)).trans reg11_10
      have reg12_11 : t12.regs.get? .x11 = some c.input := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x14 .x11 upper (by decide) (by decide) (by decide)).trans reg11_11
      have reg12_12 : t12.regs.get? .x12 = some key := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x14 .x12 upper (by decide) (by decide) (by decide)).trans reg11_12
      have reg12_13 : t12.regs.get? .x13 = some units := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x14 .x13 upper (by decide) (by decide) (by decide)).trans reg11_13
      have reg12_14 : t12.regs.get? .x14 = some upper := by rw [state12]; exact readAdvancedSame c.base 11 t11 .x14 upper (by decide)
      obtain ⟨t13, state13⟩ : ∃ t, t = writeAdvanced c.base 12 t12 .x14 inverse := ⟨_, rfl⟩
      have step12 : ClosedSingle c p 12 t12 t13 := by
        rw [state13]
        apply closedWrite b stable12 image12 12 pc12 .x14 inverse (by decide)
        intro m regs
        apply execute_addi (value := upper)
        · exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg12_14)
        · change (wX_bits (.Regidx 14) (upper + sign_extend (m := 64) (0xfd9#12))).run m = _
          rw [show upper + sign_extend (m := 64) (0xfd9#12) = inverse from by decide +kernel]
          rfl
      have event12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := rfl
      have stable13 : Stable p s t13 := by
        rw [state13]
        exact stable_write stable12 c.base 12 .x14 inverse (by decide)
      have image13 : ImageMapped (p.view t13) c.base := by
        rw [state13]
        exact imageAfterWrite (p := p) (t := t12) 12 .x14 inverse image12
      have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
        rw [state13]
        exact pc_after 12 13 t12 .x14 inverse (by decide)
      have mem13 : t13.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state13]
        exact mem12
      have reg13_10 : t13.regs.get? .x10 = some c.state := by rw [state13]; exact (readAdvancedOther c.base 12 t12 .x14 .x10 inverse (by decide) (by decide) (by decide)).trans reg12_10
      have reg13_11 : t13.regs.get? .x11 = some c.input := by rw [state13]; exact (readAdvancedOther c.base 12 t12 .x14 .x11 inverse (by decide) (by decide) (by decide)).trans reg12_11
      have reg13_12 : t13.regs.get? .x12 = some key := by rw [state13]; exact (readAdvancedOther c.base 12 t12 .x14 .x12 inverse (by decide) (by decide) (by decide)).trans reg12_12
      have reg13_13 : t13.regs.get? .x13 = some units := by rw [state13]; exact (readAdvancedOther c.base 12 t12 .x14 .x13 inverse (by decide) (by decide) (by decide)).trans reg12_13
      have reg13_14 : t13.regs.get? .x14 = some inverse := by rw [state13]; exact readAdvancedSame c.base 12 t12 .x14 inverse (by decide)
      obtain ⟨t14, state14⟩ : ∃ t, t = writeAdvanced c.base 13 t13 .x13 product := ⟨_, rfl⟩
      have step13 : ClosedSingle c p 13 t13 t14 := by
        rw [state14]
        apply closedWrite b stable13 image13 13 pc13 .x13 product (by decide)
        intro m regs
        apply Libp2p.ShellSize.RISCV64.execute_multiply (x := units) (y := inverse)
        · exact readR13 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)] using reg13_13)
        · exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg13_14)
        · rfl
      have event13 : observe c.base (siteAt 13) t13 = expectedEvent c 13 := rfl
      have stable14 : Stable p s t14 := by
        rw [state14]
        exact stable_write stable13 c.base 13 .x13 product (by decide)
      have image14 : ImageMapped (p.view t14) c.base := by
        rw [state14]
        exact imageAfterWrite (p := p) (t := t13) 13 .x13 product image13
      have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
        rw [state14]
        exact pc_after 13 14 t13 .x13 product (by decide)
      have mem14 : t14.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state14]
        exact mem13
      have reg14_10 : t14.regs.get? .x10 = some c.state := by rw [state14]; exact (readAdvancedOther c.base 13 t13 .x13 .x10 product (by decide) (by decide) (by decide)).trans reg13_10
      have reg14_11 : t14.regs.get? .x11 = some c.input := by rw [state14]; exact (readAdvancedOther c.base 13 t13 .x13 .x11 product (by decide) (by decide) (by decide)).trans reg13_11
      have reg14_12 : t14.regs.get? .x12 = some key := by rw [state14]; exact (readAdvancedOther c.base 13 t13 .x13 .x12 product (by decide) (by decide) (by decide)).trans reg13_12
      have reg14_13 : t14.regs.get? .x13 = some product := by rw [state14]; exact readAdvancedSame c.base 13 t13 .x13 product (by decide)
      have reg14_14 : t14.regs.get? .x14 = some inverse := by rw [state14]; exact (readAdvancedOther c.base 13 t13 .x13 .x14 product (by decide) (by decide) (by decide)).trans reg13_14
      obtain ⟨t15, state15⟩ : ∃ t, t = writeAdvanced c.base 14 t14 .x14 map := ⟨_, rfl⟩
      have step14 : ClosedSingle c p 14 t14 t15 := by
        rw [state15]
        have grant : Readable c c.mapFieldAddress 8 := ⟨rfl, .inr (.inr (.inr (.inr rfl)))⟩
        apply closedLoad b stable14 image14 14 pc14 1496 (.Regidx 10) (.Regidx 14) .x14
          (by decide) rfl c.state c.mapFieldAddress rfl grant map
          (by
            have same : word p t14 c.mapFieldAddress = word p (patchWord s (p.physical c.handleAddress) handle) c.mapFieldAddress := by
              unfold word Placement.view
              rw [mem14]
            exact same.trans ((read_after_handle b grant handle).trans b.mapWord)) map
        · intro m regs
          exact readR10 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)] using reg14_10)
        · intro m
          rfl
      have event14 : observe c.base (siteAt 14) t14 = expectedEvent c 14 := by
        change Observation.mk _ _ ((t14.regs.get? .x10).map fun ptr => (false, ptr + 1496#64, 8)) = _
        rw [reg14_10]
        rfl
      have stable15 : Stable p s t15 := by
        rw [state15]
        exact stable_write stable14 c.base 14 .x14 map (by decide)
      have image15 : ImageMapped (p.view t15) c.base := by
        rw [state15]
        exact imageAfterWrite (p := p) (t := t14) 14 .x14 map image14
      have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
        rw [state15]
        exact pc_after 14 15 t14 .x14 map (by decide)
      have mem15 : t15.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state15]
        exact mem14
      have reg15_10 : t15.regs.get? .x10 = some c.state := by rw [state15]; exact (readAdvancedOther c.base 14 t14 .x14 .x10 map (by decide) (by decide) (by decide)).trans reg14_10
      have reg15_11 : t15.regs.get? .x11 = some c.input := by rw [state15]; exact (readAdvancedOther c.base 14 t14 .x14 .x11 map (by decide) (by decide) (by decide)).trans reg14_11
      have reg15_12 : t15.regs.get? .x12 = some key := by rw [state15]; exact (readAdvancedOther c.base 14 t14 .x14 .x12 map (by decide) (by decide) (by decide)).trans reg14_12
      have reg15_13 : t15.regs.get? .x13 = some product := by rw [state15]; exact (readAdvancedOther c.base 14 t14 .x14 .x13 map (by decide) (by decide) (by decide)).trans reg14_13
      have reg15_14 : t15.regs.get? .x14 = some map := by rw [state15]; exact readAdvancedSame c.base 14 t14 .x14 map (by decide)
      obtain ⟨t16, state16⟩ : ∃ t, t = writeAdvanced c.base 15 t15 .x14 mapping := ⟨_, rfl⟩
      have step15 : ClosedSingle c p 15 t15 t16 := by
        rw [state16]
        apply closedWrite b stable15 image15 15 pc15 .x14 mapping (by decide)
        intro m regs
        apply Libp2p.ShellSize.RISCV64.execute_add (x := map) (y := c.state)
        · exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg15_14)
        · exact readR10 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)] using reg15_10)
        · rfl
      have event15 : observe c.base (siteAt 15) t15 = expectedEvent c 15 := rfl
      have stable16 : Stable p s t16 := by
        rw [state16]
        exact stable_write stable15 c.base 15 .x14 mapping (by decide)
      have image16 : ImageMapped (p.view t16) c.base := by
        rw [state16]
        exact imageAfterWrite (p := p) (t := t15) 15 .x14 mapping image15
      have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
        rw [state16]
        exact pc_after 15 16 t15 .x14 mapping (by decide)
      have mem16 : t16.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state16]
        exact mem15
      have reg16_10 : t16.regs.get? .x10 = some c.state := by rw [state16]; exact (readAdvancedOther c.base 15 t15 .x14 .x10 mapping (by decide) (by decide) (by decide)).trans reg15_10
      have reg16_11 : t16.regs.get? .x11 = some c.input := by rw [state16]; exact (readAdvancedOther c.base 15 t15 .x14 .x11 mapping (by decide) (by decide) (by decide)).trans reg15_11
      have reg16_12 : t16.regs.get? .x12 = some key := by rw [state16]; exact (readAdvancedOther c.base 15 t15 .x14 .x12 mapping (by decide) (by decide) (by decide)).trans reg15_12
      have reg16_13 : t16.regs.get? .x13 = some product := by rw [state16]; exact (readAdvancedOther c.base 15 t15 .x14 .x13 mapping (by decide) (by decide) (by decide)).trans reg15_13
      have reg16_14 : t16.regs.get? .x14 = some mapping := by rw [state16]; exact readAdvancedSame c.base 15 t15 .x14 mapping (by decide)
      obtain ⟨t17, state17⟩ : ∃ t, t = writeAdvanced c.base 16 t16 .x12 disp := ⟨_, rfl⟩
      have step16 : ClosedSingle c p 16 t16 t17 := by
        rw [state17]
        apply closedWrite b stable16 image16 16 pc16 .x12 disp (by decide)
        intro m regs
        apply shift_left (x := key)
        · exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg16_12)
        · rfl
      have event16 : observe c.base (siteAt 16) t16 = expectedEvent c 16 := rfl
      have stable17 : Stable p s t17 := by
        rw [state17]
        exact stable_write stable16 c.base 16 .x12 disp (by decide)
      have image17 : ImageMapped (p.view t17) c.base := by
        rw [state17]
        exact imageAfterWrite (p := p) (t := t16) 16 .x12 disp image16
      have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by
        rw [state17]
        exact pc_after 16 17 t16 .x12 disp (by decide)
      have mem17 : t17.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state17]
        exact mem16
      have reg17_10 : t17.regs.get? .x10 = some c.state := by rw [state17]; exact (readAdvancedOther c.base 16 t16 .x12 .x10 disp (by decide) (by decide) (by decide)).trans reg16_10
      have reg17_11 : t17.regs.get? .x11 = some c.input := by rw [state17]; exact (readAdvancedOther c.base 16 t16 .x12 .x11 disp (by decide) (by decide) (by decide)).trans reg16_11
      have reg17_12 : t17.regs.get? .x12 = some disp := by rw [state17]; exact readAdvancedSame c.base 16 t16 .x12 disp (by decide)
      have reg17_13 : t17.regs.get? .x13 = some product := by rw [state17]; exact (readAdvancedOther c.base 16 t16 .x12 .x13 disp (by decide) (by decide) (by decide)).trans reg16_13
      have reg17_14 : t17.regs.get? .x14 = some mapping := by rw [state17]; exact (readAdvancedOther c.base 16 t16 .x12 .x14 disp (by decide) (by decide) (by decide)).trans reg16_14
      obtain ⟨t18, state18⟩ : ∃ t, t = writeAdvanced c.base 17 t17 .x14 address := ⟨_, rfl⟩
      have step17 : ClosedSingle c p 17 t17 t18 := by
        rw [state18]
        apply closedWrite b stable17 image17 17 pc17 .x14 address (by decide)
        intro m regs
        apply Libp2p.ShellSize.RISCV64.execute_add (x := mapping) (y := disp)
        · exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg17_14)
        · exact readR12 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)] using reg17_12)
        · change (wX_bits (.Regidx 14) (mapping + disp)).run m = _
          rw [mapSum c]
          rfl
      have event17 : observe c.base (siteAt 17) t17 = expectedEvent c 17 := rfl
      have stable18 : Stable p s t18 := by
        rw [state18]
        exact stable_write stable17 c.base 17 .x14 address (by decide)
      have image18 : ImageMapped (p.view t18) c.base := by
        rw [state18]
        exact imageAfterWrite (p := p) (t := t17) 17 .x14 address image17
      have pc18 : t18.regs.get? .PC = some (sitePC c.base 18) := by
        rw [state18]
        exact pc_after 17 18 t17 .x14 address (by decide)
      have mem18 : t18.mem = (patchWord s (p.physical c.handleAddress) handle).mem := by
        rw [state18]
        exact mem17
      have reg18_10 : t18.regs.get? .x10 = some c.state := by rw [state18]; exact (readAdvancedOther c.base 17 t17 .x14 .x10 address (by decide) (by decide) (by decide)).trans reg17_10
      have reg18_11 : t18.regs.get? .x11 = some c.input := by rw [state18]; exact (readAdvancedOther c.base 17 t17 .x14 .x11 address (by decide) (by decide) (by decide)).trans reg17_11
      have reg18_12 : t18.regs.get? .x12 = some disp := by rw [state18]; exact (readAdvancedOther c.base 17 t17 .x14 .x12 address (by decide) (by decide) (by decide)).trans reg17_12
      have reg18_13 : t18.regs.get? .x13 = some product := by rw [state18]; exact (readAdvancedOther c.base 17 t17 .x14 .x13 address (by decide) (by decide) (by decide)).trans reg17_13
      have reg18_14 : t18.regs.get? .x14 = some address := by rw [state18]; exact readAdvancedSame c.base 17 t17 .x14 address (by decide)
      obtain ⟨t19, state19⟩ : ∃ t, t = storedMap c.base (p.physical c.mapAddress) index 18 t18 := ⟨_, rfl⟩
      have step18 : ClosedSingle c p 18 t18 t19 := by
        rw [state19]
        apply closedMap b stable18 image18 pc18 within product (indexLowWord c.binding)
        · intro m regs
          exact readR14 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)] using reg18_14)
        · intro m regs
          exact readR13 m _ (by rw [regs]; simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)] using reg18_13)
      have stable19 : Stable p s t19 := by
        rw [state19]
        exact (stable_patch_map b (stable18.put .nextPC _ rfl) within index).put .PC _ rfl
      have image19 : ImageMapped (p.view t19) c.base := by
        rw [state19]
        exact image_patched_map b image18 index
      have pc19 : t19.regs.get? .PC = some (sitePC c.base 19) := by
        rw [state19, ← next_pc c.base 18 19 (by decide)]
        exact read_put _ _ _
      obtain ⟨final, tail, stableFinal, status, memory⟩ := lastTwo b stable19 image19 pc19 link
      have event18 : observe c.base (siteAt 18) t18 = expectedEvent c 18 := by
        change Observation.mk _ _ ((t18.regs.get? .x14).map fun ptr => (true, ptr, 4)) = _
        rw [reg18_14]
        rfl
      have exec := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <| step5.cons <| step6.cons <| step7.cons <| step8.cons <| step9.cons <| step10.cons <| step11.cons <| step12.cons <| step13.cons <| step14.cons <| step15.cons <| step16.cons <| step17.cons <| step18.cons <| tail
      rw [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10, event11, event12, event13, event14, event15, event16, event17, event18] at exec
      refine ⟨final, ?_, stableFinal, status, ?_⟩
      · simpa [path, patchEnabled] using exec
      · rw [memory, state19, storedMapMemory, resultState, if_pos within]
        exact patchU32_mem_congr _ _ _ _ mem18
    exact run
  · have patchDisabled : c.binding.writesMap = false := by simp [Binding.writesMap, within]
    let t8 := jumpAdvanced c.base 7 t7 (sitePC c.base 19)
    have step7 : ClosedSingle c p 7 t7 t8 := by
      apply closedJump b stable7 image7 7 pc7 (sitePC c.base 19)
      intro m stable regs
      simpa only [within, if_false] using branch m stable regs
    have stable8 : Stable p s t8 := stable_branch stable7 c.base 7 _
    have image8 : ImageMapped (p.view t8) c.base := image7
    have pc19 : t8.regs.get? .PC = some (sitePC c.base 19) := read_put _ _ _
    obtain ⟨final, tail, stableFinal, status, memory⟩ := lastTwo b stable8 image8 pc19 link
    have exec := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <| step5.cons <| step6.cons <| step7.cons <| tail
    rw [event0, event1, event2, event3, event4, event5, event6, event7] at exec
    refine ⟨final, ?_, stableFinal, status, ?_⟩
    · simpa [path, patchDisabled] using exec
    · rw [memory, resultState, if_neg within]
      exact mem7

end Libp2p.QConnBind.RISCV64
