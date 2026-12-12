import Proofs.QConnOfRISCV64Boundary
import Proofs.ShellAddressRISCV64Operands
import Proofs.QConnOfRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.QConnOfRISCV64Interleavings

namespace Libp2p.QConnOf.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_addi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset patchByte mappedBytes_peers view_patch_peer applyPeerWrites applyPeerWrites_regs put_patch_commute patchWord_commute_peers)

theorem next_pc (base : Address) (i j : Fin 27)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

structure Single (c : Call) (i : Fin 27) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 27}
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

theorem writeStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (different : .nextPC ≠ r)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) r v)) :
    Single c i t (writeAdvanced c.base i t r v) := by
  apply one b stable loaded pc
  apply retire_site (siteAt_mem i) (sitePC c.base i) (sequentialTarget c.base i) pc semantic
  change (put (prepared c.base i t) r v).regs.get? .nextPC = _
  rw [read_put_other _ _ _ _ different]
  exact read_put _ _ _

theorem jumpStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) .nextPC target)) :
    Single c i t (jumpAdvanced c.base i t target) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) target pc semantic (read_put _ _ _)

def fallthrough (base : Address) (i : Fin 27) (t : Machine) : Machine :=
  put (prepared base i t) .PC (sequentialTarget base i)

theorem fallStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (prepared c.base i t)) :
    Single c i t (fallthrough c.base i t) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) _ pc semantic (read_put _ _ _)

theorem aligned_sum (a b : Address) (n : Nat) (divides : n ∣ 2^64)
    (ha : a.toNat % n = 0) (hb : b.toNat % n = 0) :
    (a + b).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, ha, hb]
  simp

theorem reader_byte {c : Call} {a : Address} {n : Nat} (grant : Readable c a n) (j : Nat)
    (hj : j < n) :
    (∃ k < c.lookup.extent, a + BitVec.ofNat 64 j = c.state + BitVec.ofNat 64 k) ∨
    (∃ k < argumentBytes, a + BitVec.ofNat 64 j = c.input + BitVec.ofNat 64 k) := by
  have hi := c.lookup.layout.connections.startAfterHeader
  have ext := c.lookup.layout.connections.inState
  cases grant with
  | input => exact .inr ⟨j, hj, rfl⟩
  | count => exact .inl ⟨1304 + j, by omega, by rw [Call.countAddress, address_offset]⟩
  | start => exact .inl ⟨1296 + j, by omega, by rw [Call.startAddress, address_offset]⟩
  | map => exact .inl ⟨1496 + j, by omega, by rw [Call.mapFieldAddress, address_offset]⟩
  | index h =>
    have fit := c.lookup.map_fits h
    exact .inl ⟨c.lookup.mapOffset + j, by omega, (address_offset _ _ _ )⟩
  | phase _ h =>
    have fit := c.lookup.row_fits h
    change c.lookup.offset + 1680 ≤ c.lookup.extent at fit
    exact .inl ⟨c.lookup.offset + 4 + j, by omega,
      by unfold Call.phaseAddress Call.rowAddress; rw [address_offset, address_offset, Nat.add_assoc]⟩
  | flags _ h _ =>
    have fit := c.lookup.row_fits h
    change c.lookup.offset + 1680 ≤ c.lookup.extent at fit
    exact .inl ⟨c.lookup.offset + 8 + j, by omega,
      by unfold Call.flagsAddress Call.rowAddress; rw [address_offset, address_offset, Nat.add_assoc]⟩
  | handle _ h _ _ =>
    have fit := c.lookup.row_fits h
    change c.lookup.offset + 1680 ≤ c.lookup.extent at fit
    exact .inl ⟨c.lookup.offset + 1664 + j, by omega,
      by unfold Call.handleAddress Call.rowAddress; rw [address_offset, address_offset, Nat.add_assoc]⟩

theorem readable_aligned8 {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) {a : Address} (grant : Readable c a 8) : a.toNat % 8 = 0 := by
  have row : c.rowAddress.toNat % 8 = 0 := by
    apply aligned_sum _ _ _ (by decide) b.stateAligned
    simp only [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    exact c.lookup.offset_aligned
  cases grant with
  | input => exact b.inputAligned
  | count => exact aligned_sum _ _ _ (by decide) b.stateAligned (by decide)
  | start => exact aligned_sum _ _ _ (by decide) b.stateAligned (by decide)
  | map => exact aligned_sum _ _ _ (by decide) b.stateAligned (by decide)
  | flags => exact aligned_sum _ _ _ (by decide) row (by decide)
  | handle => exact aligned_sum _ _ _ (by decide) row (by decide)

theorem readable_aligned4 {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) {a : Address} (grant : Readable c a 4) : a.toNat % 4 = 0 := by
  have base : c.state.toNat % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), b.stateAligned]
  cases grant with
  | index =>
    apply aligned_sum _ _ _ (by decide) base
    simp only [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    exact c.lookup.map_aligned
  | phase =>
    have row : c.rowAddress.toNat % 4 = 0 := by
      apply aligned_sum _ _ _ (by decide) base
      simp only [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), c.lookup.offset_aligned]
    exact aligned_sum _ _ _ (by decide) row (by decide)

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

theorem prepared_regs_peers (base : Address) (i : Fin 27) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


def ClosedSingle (c : Call) (p : Placement) (i : Fin 27) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 27} {t u f : Machine} {events : List Observation}
    (one : ClosedSingle c p i t u) (rest : ClosedExecution c.base c.stop (PeerSafe c p) u events f) :
    ClosedExecution c.base c.stop (PeerSafe c p) t (observe c.base (siteAt i) t :: events) f :=
  .next one rest

theorem peerContext {c : Call} {p : Placement} {s t : Machine}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) c.base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) c.base := by
  refine ⟨stable.trans (stable_peers p t writes (fun w m => (safe w m).1)), ?_⟩
  exact image_peers p t c.base writes imageHere (fun w m i hi => (safe w m).2.1 i (by
    have extent : image.length ≤ executableExtent := by decide +kernel
    omega))

theorem Single.step {c : Call} {i : Fin 27} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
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

theorem closedJump {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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

theorem closedFall {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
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

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem inputU32 {mapping : LinuxMapping} {s : Machine} {address base offset : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data)) (aligned : address.toNat % 4 = 0)
    (src : regidx) (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := Libp2p.ShellPollSet.RISCV64.four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem closedLoad {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (readable_aligned8 b grant) src (readReg m (prepared_regs_peers c.base i t writes))
    sum (b.readUnmasked m stableM address 8 grant)
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    by
      intro w member j hj
      rcases reader_byte grant j hj with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
      · rw [same]
        exact (safe w member).2.2.2.2.1 k hk
      · rw [same]
        exact (safe w member).2.2.2.2.2 k hk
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

theorem closedLoad32 {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (disp : BitVec 12) (src dst : regidx) (r : Register) (different : .nextPC ≠ r)
    (shape : (siteAt i).scalar = .LOAD (disp, src, dst, true, 4))
    (pointer address : Address) (sum : pointer + sign_extend (m := 64) disp = address)
    (grant : Readable c address 4) (value : BitVec 32) (data : mappedBytes (p.view t) address 4 = value)
    (rValue : RegisterType r)
    (readReg : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst (value.setWidth 64)).run m = .ok () (put m r rValue)) :
    ClosedSingle c p i t (writeAdvanced c.base i t r rValue) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  let m := prepared c.base i u
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have stableM := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have physical := (b.read m stableM address 4 grant).ordinary
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := b.dataProfile m stableM
  have access := inputU32 status mode atStatus mp user trans physical
    (readable_aligned4 b grant) src (readReg m (prepared_regs_peers c.base i t writes))
    sum (b.readUnmasked m stableM address 4 grant)
  have apart : ∀ w ∈ writes, ∀ j < 4, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    by
      intro w member j hj
      rcases reader_byte grant j hj with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
      · rw [same]
        exact (safe w member).2.2.2.2.1 k hk
      · rw [same]
        exact (safe w member).2.2.2.2.2 k hk
  have cell : mappedBytes (p.view m) address 4 = value := by
    change mappedBytes (p.view u) address 4 = _
    change mappedBytes (p.view (applyPeerWrites t writes)) address 4 = _
    rw [mappedBytes_peers p t _ 4 writes apart]
    exact data
  rw [cell] at access
  have effect := ShellAddress.RISCV64.executeUnsignedLoad m _ disp src dst 4 (.inr (.inl rfl)) value access (writeReg m)
  have semantics : (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r rValue) := by
    rw [shape]
    exact effect
  have step := writeStep b stable' image' i pc' r rValue different semantics
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

set_option linter.unusedSimpArgs false in
theorem output_vmem {s : Machine} {pointer address physical value : Address} {dst : regidx} (disp : BitVec 12)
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

theorem closedOutput {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (pointer : Address) (effective : pointer + sign_extend (m := 64) disp = c.output)
    (value : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok pointer m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok value m) :
    ClosedSingle c p i t (storedOutput c.base (p.physical c.output) value i t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let w := applyPeerWrites t writes
  let before := prepared c.base i w
  have stableBefore := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have beforeRegs := prepared_regs_peers c.base i t writes
  have write := output_vmem (value := value) disp effective (b.writeOutput before stableBefore)
    b.outputAligned (readDst before beforeRegs)
  have storeEffect := execute_store_value before _ value src dst disp (readVal before beforeRegs) write
  have effect : (executeScalar (siteAt i).scalar).run before =
      .ok (.Retire_Success ()) (patchWord before (p.physical c.output) value) := by
    rw [shape]
    exact storeEffect
  have pc' : w.regs.get? .PC = some (sitePC c.base i) := by
    simpa only [w, applyPeerWrites_regs] using pc
  have each := retire_site (siteAt_mem i) (sitePC c.base i) (sequentialTarget c.base i) pc'
    effect (read_put _ _ _)
  have step := (one b stable' image' pc' each).step
  have apart : ∀ z ∈ writes, ∀ j < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 j :=
    fun z member => (safe z member).2.2.1
  simpa only [w, before, observe_peers, storedOutput, prepared, put_peers,
    patchWord_commute_peers _ _ _ writes apart] using step

theorem written_registers (s : Machine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := rfl

theorem imageAfterWrite {p : Placement} {base : Address} {t : Machine}
    (i : Fin 27) (r : Register) (v : RegisterType r)
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base i t r v)) base :=
  MemStable.image (s := t) (t := writeAdvanced base i t r v) rfl loaded

theorem readAdvancedSame (base : Address) (i : Fin 27) (t : Machine)
    (r : Register) (v : RegisterType r) (npc : .PC ≠ r) :
    (writeAdvanced base i t r v).regs.get? r = some v := by
  simp only [writeAdvanced, finishAt, read_put_other _ _ _ _ (Ne.symm npc), read_put]

theorem readAdvancedOther (base : Address) (i : Fin 27) (t : Machine)
    (dst r : Register) (v : RegisterType dst) (npc : .PC ≠ r)
    (nnext : .nextPC ≠ r) (ndst : dst ≠ r) :
    (writeAdvanced base i t dst v).regs.get? r = t.regs.get? r := by
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (Ne.symm npc),
    read_put_other _ _ _ _ (Ne.symm nnext), read_put_other _ _ _ _ (Ne.symm ndst)]

theorem readStoredOutput (base physical value : Address) (i : Fin 27) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (storedOutput base physical value i t).regs.get? r = t.regs.get? r := by
  simp only [storedOutput, written_registers, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]

theorem readJumped (base : Address) (i : Fin 27) (t : Machine) (target : Address)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  simp only [jumpAdvanced, finishAt, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]


end Libp2p.QConnOf.RISCV64
