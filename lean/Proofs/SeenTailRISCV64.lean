import Proofs.SeenTailRISCV64Boundary
import Proofs.SeenTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.SeenTailRISCV64Interleavings

namespace Libp2p.SeenTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_addi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 17)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 17) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 17}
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
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
  have ⟨entries, count, head, used⟩ := fieldsFit b.layout
  unfold entriesField SeenArgs.entriesField at entries
  unfold capacityField SeenArgs.capacityField at count
  unfold headField at head
  unfold usedField at used
  rcases grant.2 with rfl | rfl | rfl | rfl
  · exact ⟨1536 + j, by omega, address_offset _ 1536 j⟩
  · exact ⟨1528 + j, by omega, address_offset _ 1528 j⟩
  · exact ⟨1376 + j, by omega, address_offset _ 1376 j⟩
  · exact ⟨1368 + j, by omega, address_offset _ 1368 j⟩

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

theorem prepared_regs_peers (base : Address) (i : Fin 17) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 17) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 17} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 17} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i)) (out : Fin 1)
    (dst : regidx) (shape : (siteAt i).scalar = .STORE (0, .Regidx 13, dst, 8))
    (value : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok (c.output out) m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits (.Regidx 13)).run m = .ok value m) :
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
    (b : Boundary c p s) (stable : Stable p s t) (i : Fin 17) (out : Fin 1) (value : Address) :
    Stable p s (stored c.base (p.physical (c.output out)) value i t) :=
  (stable_patch b (stable.put .nextPC _ rfl) out value).put .PC _ rfl

private theorem image_stored {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base) (i : Fin 17) (out : Fin 1) (value : Address) :
    ImageMapped (p.view (stored c.base (p.physical (c.output out)) value i t)) c.base :=
  image_patched b (t := prepared c.base i t) loaded out value

private theorem written_registers (s : Machine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := rfl

private theorem imageAfterWrite {p : Placement} {base : Address} {t : Machine}
    (i : Fin 17) (r : Register) (v : RegisterType r)
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base i t r v)) base :=
  MemStable.image (s := t) (t := writeAdvanced base i t r v) rfl loaded

private theorem readAdvancedSame (base : Address) (i : Fin 17) (t : Machine)
    (r : Register) (v : RegisterType r) (npc : .PC ≠ r) :
    (writeAdvanced base i t r v).regs.get? r = some v := by
  simp only [writeAdvanced, finishAt, read_put_other _ _ _ _ (Ne.symm npc), read_put]

private theorem readAdvancedOther (base : Address) (i : Fin 17) (t : Machine)
    (dst r : Register) (v : RegisterType dst) (npc : .PC ≠ r)
    (nnext : .nextPC ≠ r) (ndst : dst ≠ r) :
    (writeAdvanced base i t dst v).regs.get? r = t.regs.get? r := by
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (Ne.symm npc),
    read_put_other _ _ _ _ (Ne.symm nnext), read_put_other _ _ _ _ (Ne.symm ndst)]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (argOutput : s.regs.get? .x11 = some (c.output 0))
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s (path.map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
  let t0 := s
  let used := word p s c.usedField
  let head := word p s c.headField
  let count := word p s c.countField
  let entries := word p s c.entriesField
  let delta := head - used
  let sign := signMask delta
  let adjustment := sign &&& count
  let row := delta + adjustment
  let stride : Address := 96
  let relative := row * stride
  let position := relative + entries
  let negUsed := -used
  let mask := signMask negUsed
  let result := c.result p s
  have result_eq : position &&& mask = result :=
    scalarOffset_eq _ _ _ _ b.layout.table.countBound b.layout.headBound b.layout.usedBound
  have stable0 := Stable.refl p s
  have image0 := loaded
  let t1 := writeAdvanced c.base 0 t0 .x12 used
  have step0 : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b stable0 image0 0 pc0 1536 (.Regidx 10) (.Regidx 12) .x12 (by decide) rfl
      c.state c.usedField rfl ⟨rfl, .inl rfl⟩ used rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable1 := stable_write stable0 c.base 0 .x12 used (by decide)
  have image1 : ImageMapped (p.view t1) c.base :=
    imageAfterWrite (p := p) (t := t0) 0 .x12 used image0
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x10).map fun p => (p + 1536#64, 8)) = _
    simp (disch := decide) only [t0, readAdvancedOther, argState]
    rfl
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x13 head
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedLoad b stable1 image1 1 pc1 1528 (.Regidx 10) (.Regidx 13) .x13 (by decide) rfl
      c.state c.headField rfl ⟨rfl, .inr (.inl rfl)⟩ head rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable2 := stable_write stable1 c.base 1 .x13 head (by decide)
  have image2 : ImageMapped (p.view t2) c.base :=
    imageAfterWrite (p := p) (t := t1) 1 .x13 head image1
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map fun p => (p + 1528#64, 8)) = _
    simp (disch := decide) only [t1, t0, readAdvancedOther, argState]
    rfl
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x14 count
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedLoad b stable2 image2 2 pc2 1376 (.Regidx 10) (.Regidx 14) .x14 (by decide) rfl
      c.state c.countField rfl ⟨rfl, .inr (.inr (.inl rfl))⟩ count rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable3 := stable_write stable2 c.base 2 .x14 count (by decide)
  have image3 : ImageMapped (p.view t3) c.base :=
    imageAfterWrite (p := p) (t := t2) 2 .x14 count image2
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := by
    change Observation.mk _ _ ((t2.regs.get? .x10).map fun p => (p + 1376#64, 8)) = _
    simp (disch := decide) only [t2, t1, t0, readAdvancedOther, argState]
    rfl
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x13 delta
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 image3 3 pc3 .x13 delta (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok head m := by
      have known : m.regs.get? .x13 = some head := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read12 : (rX_bits (.Regidx 12)).run m = .ok used m := by
      have known : m.regs.get? .x12 = some used := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_RTYPE (.Regidx 12) (.Regidx 13) (.Regidx 13) .SUB).run m = _
    exact ShellRoom.RISCV64.execute_sub m (put m .x13 delta)
      (.Regidx 13) (.Regidx 12) (.Regidx 13) head used read13 read12 rfl
  have stable4 := stable_write stable3 c.base 3 .x13 delta (by decide)
  have image4 : ImageMapped (p.view t4) c.base :=
    imageAfterWrite (p := p) (t := t3) 3 .x13 delta image3
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := rfl
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x15 sign
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 image4 4 pc4 .x15 sign (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok delta m := by
      have known : m.regs.get? .x13 = some delta := by
        rw [regs]
        simp (disch := decide) only [t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    change (execute_SHIFTIOP 63 (.Regidx 13) (.Regidx 15) .SRAI).run m = _
    exact execute_srai63 m (put m .x15 sign) (.Regidx 13) (.Regidx 15) delta read13 rfl
  have stable5 := stable_write stable4 c.base 4 .x15 sign (by decide)
  have image5 : ImageMapped (p.view t5) c.base :=
    imageAfterWrite (p := p) (t := t4) 4 .x15 sign image4
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x15 adjustment
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b stable5 image5 5 pc5 .x15 adjustment (by decide)
    intro m regs
    have read15 : (rX_bits (.Regidx 15)).run m = .ok sign m := by
      have known : m.regs.get? .x15 = some sign := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    have read14 : (rX_bits (.Regidx 14)).run m = .ok count m := by
      have known : m.regs.get? .x14 = some count := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    change (execute_RTYPE (.Regidx 14) (.Regidx 15) (.Regidx 15) .AND).run m = _
    exact ShellRoom.RISCV64.execute_and m (put m .x15 adjustment)
      (.Regidx 15) (.Regidx 14) (.Regidx 15) sign count read15 read14 rfl
  have stable6 := stable_write stable5 c.base 5 .x15 adjustment (by decide)
  have image6 : ImageMapped (p.view t6) c.base :=
    imageAfterWrite (p := p) (t := t5) 5 .x15 adjustment image5
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x13 row
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedWrite b stable6 image6 6 pc6 .x13 row (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok delta m := by
      have known : m.regs.get? .x13 = some delta := by
        rw [regs]
        simp (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read15 : (rX_bits (.Regidx 15)).run m = .ok adjustment m := by
      have known : m.regs.get? .x15 = some adjustment := by
        rw [regs]
        simp (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    change (execute_RTYPE (.Regidx 15) (.Regidx 13) (.Regidx 13) .ADD).run m = _
    exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 15) (.Regidx 13)
      delta adjustment (put m .x13 row) read13 read15 rfl
  have stable7 := stable_write stable6 c.base 6 .x13 row (by decide)
  have image7 : ImageMapped (p.view t7) c.base :=
    imageAfterWrite (p := p) (t := t6) 6 .x13 row image6
  have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced c.base 7 t7 .x14 entries
  have step7 : ClosedSingle c p 7 t7 t8 := by
    apply closedLoad b stable7 image7 7 pc7 1368 (.Regidx 10) (.Regidx 14) .x14 (by decide) rfl
      c.state c.entriesField rfl ⟨rfl, .inr (.inr (.inr rfl))⟩ entries rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable8 := stable_write stable7 c.base 7 .x14 entries (by decide)
  have image8 : ImageMapped (p.view t8) c.base :=
    imageAfterWrite (p := p) (t := t7) 7 .x14 entries image7
  have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := by
    change Observation.mk _ _ ((t7.regs.get? .x10).map fun p => (p + 1368#64, 8)) = _
    simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, readAdvancedOther, argState]
    rfl
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced c.base 8 t8 .x15 stride
  have step8 : ClosedSingle c p 8 t8 t9 := by
    apply closedWrite b stable8 image8 8 pc8 .x15 stride (by decide)
    intro m regs
    have read0 : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := by
      rfl
    change (execute_ITYPE 96 (.Regidx 0) (.Regidx 15) .ADDI).run m = _
    exact execute_addi m (put m .x15 stride) (.Regidx 0) (.Regidx 15) 96 0 read0 rfl
  have stable9 := stable_write stable8 c.base 8 .x15 stride (by decide)
  have image9 : ImageMapped (p.view t9) c.base :=
    imageAfterWrite (p := p) (t := t8) 8 .x15 stride image8
  have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := rfl
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced c.base 9 t9 .x13 relative
  have step9 : ClosedSingle c p 9 t9 t10 := by
    apply closedWrite b stable9 image9 9 pc9 .x13 relative (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok row m := by
      have known : m.regs.get? .x13 = some row := by
        rw [regs]
        simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read15 : (rX_bits (.Regidx 15)).run m = .ok stride m := by
      have known : m.regs.get? .x15 = some stride := by
        rw [regs]
        simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    change (execute_MUL (.Regidx 15) (.Regidx 13) (.Regidx 13)
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run m = _
    exact ShellSize.RISCV64.execute_multiply m (.Regidx 13) (.Regidx 15) (.Regidx 13)
      row stride (put m .x13 relative) read13 read15 rfl
  have stable10 := stable_write stable9 c.base 9 .x13 relative (by decide)
  have image10 : ImageMapped (p.view t10) c.base :=
    imageAfterWrite (p := p) (t := t9) 9 .x13 relative image9
  have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := rfl
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced c.base 10 t10 .x13 position
  have step10 : ClosedSingle c p 10 t10 t11 := by
    apply closedWrite b stable10 image10 10 pc10 .x13 position (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok relative m := by
      have known : m.regs.get? .x13 = some relative := by
        rw [regs]
        simp (disch := decide) only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read14 : (rX_bits (.Regidx 14)).run m = .ok entries m := by
      have known : m.regs.get? .x14 = some entries := by
        rw [regs]
        simp (disch := decide) only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    change (execute_RTYPE (.Regidx 14) (.Regidx 13) (.Regidx 13) .ADD).run m = _
    exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 14) (.Regidx 13)
      relative entries (put m .x13 position) read13 read14 rfl
  have stable11 := stable_write stable10 c.base 10 .x13 position (by decide)
  have image11 : ImageMapped (p.view t11) c.base :=
    imageAfterWrite (p := p) (t := t10) 10 .x13 position image10
  have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := rfl
  have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
    rw [← next_pc c.base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced c.base 11 t11 .x12 negUsed
  have step11 : ClosedSingle c p 11 t11 t12 := by
    apply closedWrite b stable11 image11 11 pc11 .x12 negUsed (by decide)
    intro m regs
    have read0 : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := by
      rfl
    have read12 : (rX_bits (.Regidx 12)).run m = .ok used m := by
      have known : m.regs.get? .x12 = some used := by
        rw [regs]
        simp (disch := decide) only [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_RTYPE (.Regidx 12) (.Regidx 0) (.Regidx 12) .SUB).run m = _
    exact ShellRoom.RISCV64.execute_sub m (put m .x12 negUsed)
      (.Regidx 0) (.Regidx 12) (.Regidx 12) 0 used read0 read12
      (by erw [show (0#64 : BitVec 64) - used = negUsed from BitVec.zero_sub used]; rfl)
  have stable12 := stable_write stable11 c.base 11 .x12 negUsed (by decide)
  have image12 : ImageMapped (p.view t12) c.base :=
    imageAfterWrite (p := p) (t := t11) 11 .x12 negUsed image11
  have event11 : observe c.base (siteAt 11) t11 = expectedEvent c 11 := rfl
  have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by
    rw [← next_pc c.base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced c.base 12 t12 .x12 mask
  have step12 : ClosedSingle c p 12 t12 t13 := by
    apply closedWrite b stable12 image12 12 pc12 .x12 mask (by decide)
    intro m regs
    have read12 : (rX_bits (.Regidx 12)).run m = .ok negUsed m := by
      have known : m.regs.get? .x12 = some negUsed := by
        rw [regs]
        simp (disch := decide) only [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_SHIFTIOP 63 (.Regidx 12) (.Regidx 12) .SRAI).run m = _
    exact execute_srai63 m (put m .x12 mask) (.Regidx 12) (.Regidx 12) negUsed read12 rfl
  have stable13 := stable_write stable12 c.base 12 .x12 mask (by decide)
  have image13 : ImageMapped (p.view t13) c.base :=
    imageAfterWrite (p := p) (t := t12) 12 .x12 mask image12
  have event12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := rfl
  have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
    rw [← next_pc c.base 12 13 (by decide)]
    exact read_put _ _ _
  let t14 := writeAdvanced c.base 13 t13 .x13 result
  have step13 : ClosedSingle c p 13 t13 t14 := by
    apply closedWrite b stable13 image13 13 pc13 .x13 result (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok position m := by
      have known : m.regs.get? .x13 = some position := by
        rw [regs]
        simp (disch := decide) only [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read12 : (rX_bits (.Regidx 12)).run m = .ok mask m := by
      have known : m.regs.get? .x12 = some mask := by
        rw [regs]
        simp (disch := decide) only [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    rw [← result_eq]
    change (execute_RTYPE (.Regidx 12) (.Regidx 13) (.Regidx 13) .AND).run m = _
    exact ShellRoom.RISCV64.execute_and m (put m .x13 (position &&& mask))
      (.Regidx 13) (.Regidx 12) (.Regidx 13) position mask read13 read12 rfl
  have stable14 := stable_write stable13 c.base 13 .x13 result (by decide)
  have image14 : ImageMapped (p.view t14) c.base :=
    imageAfterWrite (p := p) (t := t13) 13 .x13 result image13
  have event13 : observe c.base (siteAt 13) t13 = expectedEvent c 13 := rfl
  have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
    rw [← next_pc c.base 13 14 (by decide)]
    exact read_put _ _ _
  let t15 := stored c.base (p.physical (c.output 0)) result 14 t14
  have step14 : ClosedSingle c p 14 t14 t15 := by
    apply closedStore b stable14 image14 14 pc14 0 (.Regidx 11) rfl result
    · intro m regs
      have known : m.regs.get? .x11 = some (c.output 0) := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using (stable14.1.registers .x11 rfl).trans argOutput
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m regs
      have known : m.regs.get? .x13 = some result := by
        rw [regs]
        simp (disch := decide) only [t14, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
  have stable15 := stable_stored b stable14 14 0 result
  have image15 := image_stored b image14 14 0 result
  have event14 : observe c.base (siteAt 14) t14 = expectedEvent c 14 := by
    change Observation.mk _ _ ((t14.regs.get? .x11).map fun p => (p, 8)) = _
    rw [(stable14.1.registers .x11 rfl).trans argOutput]
    rfl
  have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
    rw [← next_pc c.base 14 15 (by decide)]
    exact read_put _ _ _
  let t16 := writeAdvanced c.base 15 t15 .x10 0
  have step15 : ClosedSingle c p 15 t15 t16 := by
    apply closedWrite b stable15 image15 15 pc15 .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stable16 := stable_write stable15 c.base 15 .x10 0 (by decide)
  have image16 : ImageMapped (p.view t16) c.base :=
    imageAfterWrite (p := p) (t := t15) 15 .x10 0 image15
  have event15 : observe c.base (siteAt 15) t15 = expectedEvent c 15 := rfl
  have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
    rw [← next_pc c.base 15 16 (by decide)]
    exact read_put _ _ _
  let t17 := jumpAdvanced c.base 16 t16 c.stop
  have step16 : ClosedSingle c p 16 t16 t17 := by
    apply closedJump b stable16 image16 16 pc16 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 16) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 16)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2.1⟩
  have stable17 := stable_branch stable16 c.base 16 c.stop
  have event16 : observe c.base (siteAt 16) t16 = expectedEvent c 16 := rfl
  have retire := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <| step5.cons <| step6.cons <| step7.cons <| step8.cons <| step9.cons <| step10.cons <| step11.cons <| step12.cons <| step13.cons <| step14.cons <| step15.cons <| step16.cons <| .done t17 (read_put _ _ _)
  rw [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10, event11, event12, event13, event14, event15, event16] at retire
  refine ⟨t17, retire, stable17, ?_, ?_⟩
  · simp (disch := decide) only [t17, t16, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    rfl
  · rfl

end Libp2p.SeenTail.RISCV64
