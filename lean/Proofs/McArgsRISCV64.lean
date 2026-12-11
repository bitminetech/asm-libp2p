import Proofs.McArgsRISCV64Boundary
import Proofs.McArgsRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.McArgsRISCV64Interleavings

namespace Libp2p.McArgs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_addi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 11)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 11) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 11}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u) :
    Single c i t u := by
  obtain ⟨compressed, landing⟩ := b.profile t stable
  obtain ⟨wide, lower, upper⟩ := stable.site_grants b i
  have outside : t.regs.get? .PC ≠ some c.stop := by
    rw [pc]
    intro h
    exact b.returnOutside _ (siteAt_mem i) (Option.some.inj h)
  exact ⟨pc, outside, fetch_site loaded b.even compressed (siteAt_mem i) pc wide lower upper,
    decoded_with_extensions t compressed landing (siteAt_mem i), retired⟩

private theorem writeStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) .nextPC target)) :
    Single c i t (jumpAdvanced c.base i t target) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) target pc semantic (read_put _ _ _)

private theorem aligned_sum (a b : Address) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  have mod8 (n : Nat) : n % 2^64 % 8 = n % 8 := Nat.mod_mod_of_dvd _ (by decide)
  rw [mod8, Nat.add_mod, ha, hb]

private theorem readable_aligned {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) {address : Address} (readable : Readable c address 8) :
    address.toNat % 8 = 0 := by
  rcases readable.2 with rfl | rfl | rfl | rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl

  · exact aligned_sum _ _ b.stateAligned rfl

theorem reader_byte {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    {a : Address} (grant : Readable c a 8) (j : Nat) (hj : j < 8) :
    ∃ k < c.extent, a + BitVec.ofNat 64 j = c.state + BitVec.ofNat 64 k := by
  have fields := fieldsFit b.layout
  unfold indexField capacityField entriesField at fields
  rcases grant.2 with rfl | rfl | rfl | rfl
  · exact ⟨1408 + j, by omega, address_offset _ 1408 j⟩
  · exact ⟨1400 + j, by omega, address_offset _ 1400 j⟩
  · exact ⟨1392 + j, by omega, address_offset _ 1392 j⟩
  · have stride := strideFits b.layout
    unfold McArgs.strideField at stride
    exact ⟨1416 + j, by omega, address_offset _ 1416 j⟩

open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites patchWord_commute_peers mappedBytes_peers view_patch_peer put_patch_commute)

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

theorem prepared_regs_peers (base : Address) (i : Fin 11) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 11) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 11} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 11} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m .nextPC target)) :
    ClosedSingle c p i t (jumpAdvanced c.base i t target) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have step := jumpStep b stable' image' i pc' target
    (handler (prepared c.base i u) (stable'.put .nextPC _ rfl) (prepared_regs_peers c.base i t writes))
  simpa only [u, observe_peers, jumpAdvanced, prepared, put_peers] using step.step

private theorem closedLoad {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
      obtain ⟨k, hk, same⟩ := reader_byte b grant j hj
      rw [same]
      exact (safe w member).2.2.2.2 k hk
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

private theorem mapped_congr (p : Placement) (t u : Machine) (address : Address) (n : Nat)
    (same : ∀ j < n, (p.view t).byteAt (address + BitVec.ofNat 64 j) =
      (p.view u).byteAt (address + BitVec.ofNat 64 j)) :
    mappedBytes (p.view t) address n = mappedBytes (p.view u) address n := by
  induction n using Nat.strongRecOn generalizing address with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        simpa [mappedBytes] using same 0 (by decide)
      | succ n =>
        simp only [mappedBytes]
        rw [show (p.view t).byteAt address = (p.view u).byteAt address by simpa using same 0 (by omega)]
        rw [ih (n + 1) (by omega) (address + 1#64) (by
          intro j hj
          simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using same (j + 1) (by omega))]

private theorem word_after_output {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (t : Machine) (out : Fin 4) (value address : Address)
    (read : Readable c address 8) :
    word p (patchWord t (p.physical (c.output out)) value) address = word p t address := by
  apply mapped_congr
  intro i hi
  obtain ⟨k, hk, same⟩ := reader_byte b read i hi
  rw [same]
  change ((patchWord t (p.physical (c.output out)) value).mem[
    (p.physical (c.state + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
  rw [patchWord_outside _ _ _ _ (b.separateState out k hk)]
  rfl

set_option linter.unusedSimpArgs false in
private theorem output_vmem {s : Machine} {address physical value : Address} {dst : regidx}
    (ram : VarintLength.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (read : (rX_bits dst).run s = .ok address s) :
    (vmem_write dst 0#64 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  have unmasked := ram.unmasked
  have writes := VarintLength.RISCV64.virtualWordWrite ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem closedStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i)) (out : Fin 4)
    (dst : regidx) (shape : (siteAt i).scalar = .STORE (0, .Regidx 15, dst, 8))
    (value : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok (c.output out) m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits (.Regidx 15)).run m = .ok value m) :
    ClosedSingle c p i t (stored c.base (p.physical (c.output out)) value i t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let w := applyPeerWrites t writes
  let before := prepared c.base i w
  have stableBefore := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have beforeRegs := prepared_regs_peers c.base i t writes
  have write := output_vmem (value := value) (b.write before stableBefore out)
    (b.outputAligned out) (readDst before beforeRegs)
  have storeEffect := execute_store_value before _ value dst (readVal before beforeRegs) write
  have effect : (executeScalar (siteAt i).scalar).run before =
      .ok (.Retire_Success ()) (patchWord before (p.physical (c.output out)) value) := by
    rw [shape]
    exact storeEffect
  have pc' : w.regs.get? .PC = some (sitePC c.base i) := by
    simpa only [w, applyPeerWrites_regs] using pc
  have each := retire_site (siteAt_mem i) (sitePC c.base i) (sequentialTarget c.base i) pc'
    effect (read_put _ _ _)
  have step := (one b stable' image' pc' each).step
  have apart : ∀ z ∈ writes, ∀ j < 8, z.1 ≠ p.physical (c.output out) + BitVec.ofNat 64 j :=
    fun z member => (safe z member).2.2.1 out
  simpa only [w, before, observe_peers, stored, prepared, put_peers,
    patchWord_commute_peers _ _ _ writes apart] using step

private theorem stable_stored {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (i : Fin 11) (out : Fin 4) (value : Address) :
    Stable p s (stored c.base (p.physical (c.output out)) value i t) :=
  (stable_patch b (stable.put .nextPC _ rfl) out value).put .PC _ rfl

private theorem image_stored {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base) (i : Fin 11) (out : Fin 4) (value : Address) :
    ImageMapped (p.view (stored c.base (p.physical (c.output out)) value i t)) c.base :=
  image_patched b (t := prepared c.base i t) loaded out value

private theorem word_stored {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (i : Fin 11) (out : Fin 4) (value address : Address)
    (grant : Readable c address 8) :
    word p (stored c.base (p.physical (c.output out)) value i t) address = word p t address :=
  word_after_output b (prepared c.base i t) out value address grant

private theorem result_index (c : Call) (p : Placement) (s : Machine) :
    c.result p s 0 = word p s c.indexField := by
  simp [Call.result, Call.description, describe]

private theorem result_slots (c : Call) (p : Placement) (s : Machine) :
    c.result p s 1 = word p s c.countField <<< (1 : Nat) := (shift_slots _).symm

private theorem result_entries (c : Call) (p : Placement) (s : Machine) :
    c.result p s 2 = word p s c.entriesField := by
  simp [Call.result, Call.description, describe]

private theorem result_stride (c : Call) (p : Placement) (s : Machine) :
    c.result p s 3 = word p s c.strideField := by
  simp [Call.result, Call.description, describe]

private theorem written_registers (s : Machine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (argIndex : s.regs.get? .x11 = some (c.output 0))
    (argSlots : s.regs.get? .x12 = some (c.output 1))
    (argEntries : s.regs.get? .x13 = some (c.output 2))
    (argStride : s.regs.get? .x14 = some (c.output 3))
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s (path.map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
  let t0 := s
  let index := c.result p s 0
  let rawCount := word p s c.countField
  let slots := c.result p s 1
  let entries := c.result p s 2
  let stride := c.result p s 3
  have stable0 := Stable.refl p s
  have image0 := loaded
  have indexReadable : Readable c c.indexField 8 := ⟨rfl, .inl rfl⟩
  have countReadable : Readable c c.countField 8 := ⟨rfl, .inr (.inl rfl)⟩
  have entriesReadable : Readable c c.entriesField 8 := ⟨rfl, .inr (.inr (.inl rfl))⟩
  have strideReadable : Readable c c.strideField 8 := ⟨rfl, .inr (.inr (.inr rfl))⟩
  let t1 := writeAdvanced c.base 0 t0 .x15 index
  have state0 : t0.regs.get? .x10 = some c.state := by
    simpa (disch := decide) only [t0, prepared, stored, writeAdvanced, finishAt,
      read_put_other, written_registers] using argState
  have step0 : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b stable0 image0 0 pc0 1408 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      c.state c.indexField rfl indexReadable index
    · exact (result_index c p s).symm
    · intro m regs
      have keep := state0
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable1 := stable_write stable0 c.base 0 .x15 index (by decide)
  have image1 : ImageMapped (p.view t1) c.base := image0
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x10).map fun p => (p + 1408#64, 8)) = _
    rw [state0]
    rfl
  let t2 := stored c.base (p.physical (c.output 0)) index 1 t1
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedStore b stable1 image1 1 pc1 0 (.Regidx 11) rfl index
    · intro m regs
      have keep := (stable1.1.registers .x11 rfl).trans argIndex
      have known : m.regs.get? .x11 = some (c.output 0) := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m regs
      have known : m.regs.get? .x15 = some index := by
        rw [regs]
        simp (disch := decide) only [t1, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
  have stable2 := stable_stored b stable1 1 0 index
  have image2 := image_stored b image1 1 0 index
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x11).map fun p => (p, 8)) = _
    rw [(stable1.1.registers .x11 rfl).trans argIndex]
    rfl
  let t3 := writeAdvanced c.base 2 t2 .x15 rawCount
  have state2 : t2.regs.get? .x10 = some c.state := by
    simpa (disch := decide) only [t2, t1, t0, prepared, stored, writeAdvanced, finishAt,
      read_put_other, written_registers] using argState
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedLoad b stable2 image2 2 pc2 1400 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      c.state c.countField rfl countReadable rawCount
    · exact word_stored b (t := t1) 1 0 index c.countField countReadable
    · intro m regs
      have keep := state2
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable3 := stable_write stable2 c.base 2 .x15 rawCount (by decide)
  have image3 : ImageMapped (p.view t3) c.base := image2
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := by
    change Observation.mk _ _ ((t2.regs.get? .x10).map fun p => (p + 1400#64, 8)) = _
    rw [state2]
    rfl
  let t4 := writeAdvanced c.base 3 t3 .x15 slots
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 image3 3 pc3 .x15 slots (by decide)
    intro m regs
    have known : m.regs.get? .x15 = some rawCount := by
      rw [regs]
      simp (disch := decide) only [t3, prepared, writeAdvanced, finishAt, read_put_other, read_put]
    have read : (rX_bits (.Regidx 15)).run m = .ok rawCount m := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    rw [show slots = rawCount <<< (1 : Nat) from result_slots c p s]
    exact execute_slli1 m _ rawCount read rfl
  have stable4 := stable_write stable3 c.base 3 .x15 slots (by decide)
  have image4 : ImageMapped (p.view t4) c.base := image3
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := rfl
  let t5 := stored c.base (p.physical (c.output 1)) slots 4 t4
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedStore b stable4 image4 4 pc4 1 (.Regidx 12) rfl slots
    · intro m regs
      have keep := (stable4.1.registers .x12 rfl).trans argSlots
      have known : m.regs.get? .x12 = some (c.output 1) := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · intro m regs
      have known : m.regs.get? .x15 = some slots := by
        rw [regs]
        simp (disch := decide) only [t4, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
  have stable5 := stable_stored b stable4 4 1 slots
  have image5 := image_stored b image4 4 1 slots
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := by
    change Observation.mk _ _ ((t4.regs.get? .x12).map fun p => (p, 8)) = _
    rw [(stable4.1.registers .x12 rfl).trans argSlots]
    rfl
  let t6 := writeAdvanced c.base 5 t5 .x15 entries
  have state5 : t5.regs.get? .x10 = some c.state := by
    simpa (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, stored, writeAdvanced, finishAt,
      read_put_other, written_registers] using argState
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedLoad b stable5 image5 5 pc5 1392 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      c.state c.entriesField rfl entriesReadable entries
    · exact (word_stored b (t := t4) 4 1 slots c.entriesField entriesReadable).trans
        ((word_stored b (t := t1) 1 0 index c.entriesField entriesReadable).trans (result_entries c p s).symm)
    · intro m regs
      have keep := state5
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable6 := stable_write stable5 c.base 5 .x15 entries (by decide)
  have image6 : ImageMapped (p.view t6) c.base := image5
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := by
    change Observation.mk _ _ ((t5.regs.get? .x10).map fun p => (p + 1392#64, 8)) = _
    rw [state5]
    rfl
  let t7 := stored c.base (p.physical (c.output 2)) entries 6 t6
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedStore b stable6 image6 6 pc6 2 (.Regidx 13) rfl entries
    · intro m regs
      have keep := (stable6.1.registers .x13 rfl).trans argEntries
      have known : m.regs.get? .x13 = some (c.output 2) := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · intro m regs
      have known : m.regs.get? .x15 = some entries := by
        rw [regs]
        simp (disch := decide) only [t6, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
  have stable7 := stable_stored b stable6 6 2 entries
  have image7 := image_stored b image6 6 2 entries
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := by
    change Observation.mk _ _ ((t6.regs.get? .x13).map fun p => (p, 8)) = _
    rw [(stable6.1.registers .x13 rfl).trans argEntries]
    rfl
  let t8 := writeAdvanced c.base 7 t7 .x15 stride
  have state7 : t7.regs.get? .x10 = some c.state := by
    simpa (disch := decide) only [t7, t6, prepared, stored, writeAdvanced, finishAt,
      read_put_other, written_registers] using state5
  have step7 : ClosedSingle c p 7 t7 t8 := by
    apply closedLoad b stable7 image7 7 pc7 1416 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      c.state c.strideField rfl strideReadable stride
    · exact (word_stored b (t := t6) 6 2 entries c.strideField strideReadable).trans
        ((word_stored b (t := t4) 4 1 slots c.strideField strideReadable).trans
          ((word_stored b (t := t1) 1 0 index c.strideField strideReadable).trans (result_stride c p s).symm))
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using state7
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable8 := stable_write stable7 c.base 7 .x15 stride (by decide)
  have image8 : ImageMapped (p.view t8) c.base := image7
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := by
    change Observation.mk _ _ ((t7.regs.get? .x10).map fun p => (p + 1416#64, 8)) = _
    rw [state7]
    rfl
  let t9 := stored c.base (p.physical (c.output 3)) stride 8 t8
  have step8 : ClosedSingle c p 8 t8 t9 := by
    apply closedStore b stable8 image8 8 pc8 3 (.Regidx 14) rfl stride
    · intro m regs
      have keep := (stable8.1.registers .x14 rfl).trans argStride
      have known : m.regs.get? .x14 = some (c.output 3) := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using keep
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · intro m regs
      have known : m.regs.get? .x15 = some stride := by
        rw [regs]
        simp (disch := decide) only [t8, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
  have stable9 := stable_stored b stable8 8 3 stride
  have image9 := image_stored b image8 8 3 stride
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := by
    change Observation.mk _ _ ((t8.regs.get? .x14).map fun p => (p, 8)) = _
    rw [(stable8.1.registers .x14 rfl).trans argStride]
    rfl
  let t10 := writeAdvanced c.base 9 t9 .x10 0
  have step9 : ClosedSingle c p 9 t9 t10 := by
    apply closedWrite b stable9 image9 9 pc9 .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stable10 := stable_write stable9 c.base 9 .x10 0 (by decide)
  have image10 : ImageMapped (p.view t10) c.base := image9
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := rfl
  let t11 := jumpAdvanced c.base 10 t10 c.stop
  have step10 : ClosedSingle c p 10 t10 t11 := by
    apply closedJump b stable10 image10 10 pc10 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 10) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 10)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  have stable11 := stable_branch stable10 c.base 10 c.stop
  have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := rfl
  have retire := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (.done t11 (read_put _ _ _))))))))))))
  rw [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10] at retire
  refine ⟨t11, retire, stable11, ?_, ?_⟩
  · simp (disch := decide) only [t11, t10, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    rfl
  · rfl

end Libp2p.McArgs.RISCV64
