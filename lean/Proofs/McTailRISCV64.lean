import Proofs.McTailRISCV64Boundary
import Proofs.McTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.McTailRISCV64Interleavings

namespace Libp2p.McTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_addi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 19)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 19) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 19}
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
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
  rcases readable.2 with rfl | rfl | rfl | rfl | rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl

theorem reader_byte {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    {a : Address} (grant : Readable c a 8) (j : Nat) (hj : j < 8) :
    ∃ k < c.extent, a + BitVec.ofNat 64 j = c.state + BitVec.ofNat 64 k := by
  have ⟨entries, count, stride, head, used⟩ := fieldsFit b.layout
  unfold entriesField McArgs.entriesField at entries
  unfold capacityField McArgs.capacityField at count
  unfold strideField McArgs.strideField at stride
  unfold headField at head
  unfold usedField at used
  rcases grant.2 with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1552 + j, by omega, address_offset _ 1552 j⟩
  · exact ⟨1544 + j, by omega, address_offset _ 1544 j⟩
  · exact ⟨1400 + j, by omega, address_offset _ 1400 j⟩
  · exact ⟨1392 + j, by omega, address_offset _ 1392 j⟩
  · exact ⟨1416 + j, by omega, address_offset _ 1416 j⟩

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

theorem prepared_regs_peers (base : Address) (i : Fin 19) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 19) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 19} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 19} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i))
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

private theorem closedStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 19) (pc : t.regs.get? .PC = some (sitePC c.base i)) (out : Fin 2)
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (effective : c.output 0 + sign_extend (m := 64) disp = c.output out)
    (value : Address)
    (readDst : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits dst).run m = .ok (c.output 0) m)
    (readVal : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok value m) :
    ClosedSingle c p i t (stored c.base (p.physical (c.output out)) value i t) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let w := applyPeerWrites t writes
  let before := prepared c.base i w
  have stableBefore := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have beforeRegs := prepared_regs_peers c.base i t writes
  have write := output_vmem (value := value) disp effective (b.write before stableBefore out)
    (b.outputAligned out) (readDst before beforeRegs)
  have storeEffect := execute_store_value before _ value src dst disp (readVal before beforeRegs) write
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
    (b : Boundary c p s) (stable : Stable p s t) (i : Fin 19) (out : Fin 2) (value : Address) :
    Stable p s (stored c.base (p.physical (c.output out)) value i t) :=
  (stable_patch b (stable.put .nextPC _ rfl) out value).put .PC _ rfl

private theorem image_stored {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base) (i : Fin 19) (out : Fin 2) (value : Address) :
    ImageMapped (p.view (stored c.base (p.physical (c.output out)) value i t)) c.base :=
  image_patched b (t := prepared c.base i t) loaded out value

private theorem written_registers (s : Machine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := rfl

private theorem imageAfterWrite {p : Placement} {base : Address} {t : Machine}
    (i : Fin 19) (r : Register) (v : RegisterType r)
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base i t r v)) base :=
  MemStable.image (s := t) (t := writeAdvanced base i t r v) rfl loaded

private theorem readAdvancedSame (base : Address) (i : Fin 19) (t : Machine)
    (r : Register) (v : RegisterType r) (npc : .PC ≠ r) :
    (writeAdvanced base i t r v).regs.get? r = some v := by
  simp only [writeAdvanced, finishAt, read_put_other _ _ _ _ (Ne.symm npc), read_put]

private theorem readAdvancedOther (base : Address) (i : Fin 19) (t : Machine)
    (dst r : Register) (v : RegisterType dst) (npc : .PC ≠ r)
    (nnext : .nextPC ≠ r) (ndst : dst ≠ r) :
    (writeAdvanced base i t dst v).regs.get? r = t.regs.get? r := by
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (Ne.symm npc),
    read_put_other _ _ _ _ (Ne.symm nnext), read_put_other _ _ _ _ (Ne.symm ndst)]

private theorem readStored (base physical value : Address) (i : Fin 19) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (stored base physical value i t).regs.get? r = t.regs.get? r := by
  simp only [stored, written_registers, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]

private theorem readJumped (base : Address) (i : Fin 19) (t : Machine) (target : Address)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  simp only [jumpAdvanced, prepared,
    read_put_other _ _ _ _ (Ne.symm pc), read_put_other _ _ _ _ (Ne.symm next)]

private theorem storeMemory (base physical value : Address) (i : Fin 19) (t : Machine) :
    (stored base physical value i t).mem = (patchWord t physical value).mem :=
  patchWord_mem_congr _ _ _ _ rfl

set_option maxHeartbeats 3000000 in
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
  let stride := word p s c.strideField
  let relative := row * stride
  let position := relative + entries
  let negUsed := -used
  let mask := signMask negUsed
  let byteOffset := c.result p s 0
  let resultIndex := c.result p s 1
  have pair : (position &&& mask, row &&& mask) = (byteOffset, resultIndex) :=
    scalarResult_eq _ _ _ _ _ b.layout.table.countBound b.layout.headBound b.layout.usedBound
  have result_eq : position &&& mask = byteOffset := congrArg Prod.fst pair
  have index_eq : row &&& mask = resultIndex := congrArg Prod.snd pair
  have stable0 := Stable.refl p s
  have image0 := loaded
  have read0_10 : t0.regs.get? .x10 = some (c.state) := argState
  have read0_11 : t0.regs.get? .x11 = some (c.output 0) := argOutput
  obtain ⟨t1, state1⟩ : ∃ t, t = writeAdvanced c.base 0 t0 .x12 used := ⟨_, rfl⟩
  have mem1 : t1.mem = s.mem :=
    (congrArg (·.mem) state1).trans rfl
  have step0 : ClosedSingle c p 0 t0 t1 := by
    rw [state1]
    apply closedLoad b stable0 image0 0 pc0 1552 (.Regidx 10) (.Regidx 12) .x12 (by decide) rfl
      c.state c.usedField rfl ⟨rfl, .inl rfl⟩ used rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans read0_10
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable1 : Stable p s t1 := state1.symm ▸ stable_write stable0 c.base 0 .x12 used (by decide)
  have image1 : ImageMapped (p.view t1) c.base :=
    state1.symm ▸ imageAfterWrite (p := p) (t := t0) 0 .x12 used image0
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x10).map fun p => (p + 1552#64, 8)) = _
    rw [read0_10]
    rfl
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [state1, ← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  have read1_10 : t1.regs.get? .x10 = some (c.state) := state1.symm ▸ (readAdvancedOther c.base 0 t0 .x12 .x10 (used) (by decide) (by decide) (by decide)).trans read0_10
  have read1_11 : t1.regs.get? .x11 = some (c.output 0) := state1.symm ▸ (readAdvancedOther c.base 0 t0 .x12 .x11 (used) (by decide) (by decide) (by decide)).trans read0_11
  have read1_12 : t1.regs.get? .x12 = some (used) := state1.symm ▸ readAdvancedSame c.base 0 t0 .x12 (used) (by decide)
  obtain ⟨t2, state2⟩ : ∃ t, t = writeAdvanced c.base 1 t1 .x13 head := ⟨_, rfl⟩
  have mem2 : t2.mem = s.mem :=
    (congrArg (·.mem) state2).trans mem1
  have step1 : ClosedSingle c p 1 t1 t2 := by
    rw [state2]
    apply closedLoad b stable1 image1 1 pc1 1544 (.Regidx 10) (.Regidx 13) .x13 (by decide) rfl
      c.state c.headField rfl ⟨rfl, .inr (.inl rfl)⟩ head (by unfold head word Placement.view; rw [mem1])
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans read1_10
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable2 : Stable p s t2 := state2.symm ▸ stable_write stable1 c.base 1 .x13 head (by decide)
  have image2 : ImageMapped (p.view t2) c.base :=
    state2.symm ▸ imageAfterWrite (p := p) (t := t1) 1 .x13 head image1
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map fun p => (p + 1544#64, 8)) = _
    rw [read1_10]
    rfl
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [state2, ← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  have read2_10 : t2.regs.get? .x10 = some (c.state) := state2.symm ▸ (readAdvancedOther c.base 1 t1 .x13 .x10 (head) (by decide) (by decide) (by decide)).trans read1_10
  have read2_11 : t2.regs.get? .x11 = some (c.output 0) := state2.symm ▸ (readAdvancedOther c.base 1 t1 .x13 .x11 (head) (by decide) (by decide) (by decide)).trans read1_11
  have read2_12 : t2.regs.get? .x12 = some (used) := state2.symm ▸ (readAdvancedOther c.base 1 t1 .x13 .x12 (head) (by decide) (by decide) (by decide)).trans read1_12
  have read2_13 : t2.regs.get? .x13 = some (head) := state2.symm ▸ readAdvancedSame c.base 1 t1 .x13 (head) (by decide)
  obtain ⟨t3, state3⟩ : ∃ t, t = writeAdvanced c.base 2 t2 .x14 count := ⟨_, rfl⟩
  have mem3 : t3.mem = s.mem :=
    (congrArg (·.mem) state3).trans mem2
  have step2 : ClosedSingle c p 2 t2 t3 := by
    rw [state3]
    apply closedLoad b stable2 image2 2 pc2 1400 (.Regidx 10) (.Regidx 14) .x14 (by decide) rfl
      c.state c.countField rfl ⟨rfl, .inr (.inr (.inl rfl))⟩ count (by unfold count word Placement.view; rw [mem2])
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans read2_10
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable3 : Stable p s t3 := state3.symm ▸ stable_write stable2 c.base 2 .x14 count (by decide)
  have image3 : ImageMapped (p.view t3) c.base :=
    state3.symm ▸ imageAfterWrite (p := p) (t := t2) 2 .x14 count image2
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := by
    change Observation.mk _ _ ((t2.regs.get? .x10).map fun p => (p + 1400#64, 8)) = _
    rw [read2_10]
    rfl
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [state3, ← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  have read3_10 : t3.regs.get? .x10 = some (c.state) := state3.symm ▸ (readAdvancedOther c.base 2 t2 .x14 .x10 (count) (by decide) (by decide) (by decide)).trans read2_10
  have read3_11 : t3.regs.get? .x11 = some (c.output 0) := state3.symm ▸ (readAdvancedOther c.base 2 t2 .x14 .x11 (count) (by decide) (by decide) (by decide)).trans read2_11
  have read3_12 : t3.regs.get? .x12 = some (used) := state3.symm ▸ (readAdvancedOther c.base 2 t2 .x14 .x12 (count) (by decide) (by decide) (by decide)).trans read2_12
  have read3_13 : t3.regs.get? .x13 = some (head) := state3.symm ▸ (readAdvancedOther c.base 2 t2 .x14 .x13 (count) (by decide) (by decide) (by decide)).trans read2_13
  have read3_14 : t3.regs.get? .x14 = some (count) := state3.symm ▸ readAdvancedSame c.base 2 t2 .x14 (count) (by decide)
  obtain ⟨t4, state4⟩ : ∃ t, t = writeAdvanced c.base 3 t3 .x13 delta := ⟨_, rfl⟩
  have mem4 : t4.mem = s.mem :=
    (congrArg (·.mem) state4).trans mem3
  have step3 : ClosedSingle c p 3 t3 t4 := by
    rw [state4]
    apply closedWrite b stable3 image3 3 pc3 .x13 delta (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok head m := by
      have known : m.regs.get? .x13 = some head := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read3_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read12 : (rX_bits (.Regidx 12)).run m = .ok used m := by
      have known : m.regs.get? .x12 = some used := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans read3_12
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_RTYPE (.Regidx 12) (.Regidx 13) (.Regidx 13) .SUB).run m = _
    exact ShellRoom.RISCV64.execute_sub m (put m .x13 delta)
      (.Regidx 13) (.Regidx 12) (.Regidx 13) head used read13 read12 rfl
  have stable4 : Stable p s t4 := state4.symm ▸ stable_write stable3 c.base 3 .x13 delta (by decide)
  have image4 : ImageMapped (p.view t4) c.base :=
    state4.symm ▸ imageAfterWrite (p := p) (t := t3) 3 .x13 delta image3
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := rfl
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [state4, ← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  have read4_10 : t4.regs.get? .x10 = some (c.state) := state4.symm ▸ (readAdvancedOther c.base 3 t3 .x13 .x10 (delta) (by decide) (by decide) (by decide)).trans read3_10
  have read4_11 : t4.regs.get? .x11 = some (c.output 0) := state4.symm ▸ (readAdvancedOther c.base 3 t3 .x13 .x11 (delta) (by decide) (by decide) (by decide)).trans read3_11
  have read4_12 : t4.regs.get? .x12 = some (used) := state4.symm ▸ (readAdvancedOther c.base 3 t3 .x13 .x12 (delta) (by decide) (by decide) (by decide)).trans read3_12
  have read4_13 : t4.regs.get? .x13 = some (delta) := state4.symm ▸ readAdvancedSame c.base 3 t3 .x13 (delta) (by decide)
  have read4_14 : t4.regs.get? .x14 = some (count) := state4.symm ▸ (readAdvancedOther c.base 3 t3 .x13 .x14 (delta) (by decide) (by decide) (by decide)).trans read3_14
  obtain ⟨t5, state5⟩ : ∃ t, t = writeAdvanced c.base 4 t4 .x15 sign := ⟨_, rfl⟩
  have mem5 : t5.mem = s.mem :=
    (congrArg (·.mem) state5).trans mem4
  have step4 : ClosedSingle c p 4 t4 t5 := by
    rw [state5]
    apply closedWrite b stable4 image4 4 pc4 .x15 sign (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok delta m := by
      have known : m.regs.get? .x13 = some delta := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read4_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    change (execute_SHIFTIOP 63 (.Regidx 13) (.Regidx 15) .SRAI).run m = _
    exact execute_srai63 m (put m .x15 sign) (.Regidx 13) (.Regidx 15) delta read13 rfl
  have stable5 : Stable p s t5 := state5.symm ▸ stable_write stable4 c.base 4 .x15 sign (by decide)
  have image5 : ImageMapped (p.view t5) c.base :=
    state5.symm ▸ imageAfterWrite (p := p) (t := t4) 4 .x15 sign image4
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [state5, ← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  have read5_10 : t5.regs.get? .x10 = some (c.state) := state5.symm ▸ (readAdvancedOther c.base 4 t4 .x15 .x10 (sign) (by decide) (by decide) (by decide)).trans read4_10
  have read5_11 : t5.regs.get? .x11 = some (c.output 0) := state5.symm ▸ (readAdvancedOther c.base 4 t4 .x15 .x11 (sign) (by decide) (by decide) (by decide)).trans read4_11
  have read5_12 : t5.regs.get? .x12 = some (used) := state5.symm ▸ (readAdvancedOther c.base 4 t4 .x15 .x12 (sign) (by decide) (by decide) (by decide)).trans read4_12
  have read5_13 : t5.regs.get? .x13 = some (delta) := state5.symm ▸ (readAdvancedOther c.base 4 t4 .x15 .x13 (sign) (by decide) (by decide) (by decide)).trans read4_13
  have read5_14 : t5.regs.get? .x14 = some (count) := state5.symm ▸ (readAdvancedOther c.base 4 t4 .x15 .x14 (sign) (by decide) (by decide) (by decide)).trans read4_14
  have read5_15 : t5.regs.get? .x15 = some (sign) := state5.symm ▸ readAdvancedSame c.base 4 t4 .x15 (sign) (by decide)
  obtain ⟨t6, state6⟩ : ∃ t, t = writeAdvanced c.base 5 t5 .x15 adjustment := ⟨_, rfl⟩
  have mem6 : t6.mem = s.mem :=
    (congrArg (·.mem) state6).trans mem5
  have step5 : ClosedSingle c p 5 t5 t6 := by
    rw [state6]
    apply closedWrite b stable5 image5 5 pc5 .x15 adjustment (by decide)
    intro m regs
    have read15 : (rX_bits (.Regidx 15)).run m = .ok sign m := by
      have known : m.regs.get? .x15 = some sign := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x15 ≠ .nextPC)).trans read5_15
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    have read14 : (rX_bits (.Regidx 14)).run m = .ok count m := by
      have known : m.regs.get? .x14 = some count := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)).trans read5_14
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    change (execute_RTYPE (.Regidx 14) (.Regidx 15) (.Regidx 15) .AND).run m = _
    exact ShellRoom.RISCV64.execute_and m (put m .x15 adjustment)
      (.Regidx 15) (.Regidx 14) (.Regidx 15) sign count read15 read14 rfl
  have stable6 : Stable p s t6 := state6.symm ▸ stable_write stable5 c.base 5 .x15 adjustment (by decide)
  have image6 : ImageMapped (p.view t6) c.base :=
    state6.symm ▸ imageAfterWrite (p := p) (t := t5) 5 .x15 adjustment image5
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [state6, ← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  have read6_10 : t6.regs.get? .x10 = some (c.state) := state6.symm ▸ (readAdvancedOther c.base 5 t5 .x15 .x10 (adjustment) (by decide) (by decide) (by decide)).trans read5_10
  have read6_11 : t6.regs.get? .x11 = some (c.output 0) := state6.symm ▸ (readAdvancedOther c.base 5 t5 .x15 .x11 (adjustment) (by decide) (by decide) (by decide)).trans read5_11
  have read6_12 : t6.regs.get? .x12 = some (used) := state6.symm ▸ (readAdvancedOther c.base 5 t5 .x15 .x12 (adjustment) (by decide) (by decide) (by decide)).trans read5_12
  have read6_13 : t6.regs.get? .x13 = some (delta) := state6.symm ▸ (readAdvancedOther c.base 5 t5 .x15 .x13 (adjustment) (by decide) (by decide) (by decide)).trans read5_13
  have read6_15 : t6.regs.get? .x15 = some (adjustment) := state6.symm ▸ readAdvancedSame c.base 5 t5 .x15 (adjustment) (by decide)
  obtain ⟨t7, state7⟩ : ∃ t, t = writeAdvanced c.base 6 t6 .x13 row := ⟨_, rfl⟩
  have mem7 : t7.mem = s.mem :=
    (congrArg (·.mem) state7).trans mem6
  have step6 : ClosedSingle c p 6 t6 t7 := by
    rw [state7]
    apply closedWrite b stable6 image6 6 pc6 .x13 row (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok delta m := by
      have known : m.regs.get? .x13 = some delta := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read6_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read15 : (rX_bits (.Regidx 15)).run m = .ok adjustment m := by
      have known : m.regs.get? .x15 = some adjustment := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x15 ≠ .nextPC)).trans read6_15
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    change (execute_RTYPE (.Regidx 15) (.Regidx 13) (.Regidx 13) .ADD).run m = _
    exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 15) (.Regidx 13)
      delta adjustment (put m .x13 row) read13 read15 rfl
  have stable7 : Stable p s t7 := state7.symm ▸ stable_write stable6 c.base 6 .x13 row (by decide)
  have image7 : ImageMapped (p.view t7) c.base :=
    state7.symm ▸ imageAfterWrite (p := p) (t := t6) 6 .x13 row image6
  have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [state7, ← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  have read7_10 : t7.regs.get? .x10 = some (c.state) := state7.symm ▸ (readAdvancedOther c.base 6 t6 .x13 .x10 (row) (by decide) (by decide) (by decide)).trans read6_10
  have read7_11 : t7.regs.get? .x11 = some (c.output 0) := state7.symm ▸ (readAdvancedOther c.base 6 t6 .x13 .x11 (row) (by decide) (by decide) (by decide)).trans read6_11
  have read7_12 : t7.regs.get? .x12 = some (used) := state7.symm ▸ (readAdvancedOther c.base 6 t6 .x13 .x12 (row) (by decide) (by decide) (by decide)).trans read6_12
  have read7_13 : t7.regs.get? .x13 = some (row) := state7.symm ▸ readAdvancedSame c.base 6 t6 .x13 (row) (by decide)
  obtain ⟨t8, state8⟩ : ∃ t, t = writeAdvanced c.base 7 t7 .x14 entries := ⟨_, rfl⟩
  have mem8 : t8.mem = s.mem :=
    (congrArg (·.mem) state8).trans mem7
  have step7 : ClosedSingle c p 7 t7 t8 := by
    rw [state8]
    apply closedLoad b stable7 image7 7 pc7 1392 (.Regidx 10) (.Regidx 14) .x14 (by decide) rfl
      c.state c.entriesField rfl ⟨rfl, .inr (.inr (.inr (.inl rfl)))⟩ entries (by unfold entries word Placement.view; rw [mem7])
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans read7_10
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable8 : Stable p s t8 := state8.symm ▸ stable_write stable7 c.base 7 .x14 entries (by decide)
  have image8 : ImageMapped (p.view t8) c.base :=
    state8.symm ▸ imageAfterWrite (p := p) (t := t7) 7 .x14 entries image7
  have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := by
    change Observation.mk _ _ ((t7.regs.get? .x10).map fun p => (p + 1392#64, 8)) = _
    rw [read7_10]
    rfl
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [state8, ← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  have read8_10 : t8.regs.get? .x10 = some (c.state) := state8.symm ▸ (readAdvancedOther c.base 7 t7 .x14 .x10 (entries) (by decide) (by decide) (by decide)).trans read7_10
  have read8_11 : t8.regs.get? .x11 = some (c.output 0) := state8.symm ▸ (readAdvancedOther c.base 7 t7 .x14 .x11 (entries) (by decide) (by decide) (by decide)).trans read7_11
  have read8_12 : t8.regs.get? .x12 = some (used) := state8.symm ▸ (readAdvancedOther c.base 7 t7 .x14 .x12 (entries) (by decide) (by decide) (by decide)).trans read7_12
  have read8_13 : t8.regs.get? .x13 = some (row) := state8.symm ▸ (readAdvancedOther c.base 7 t7 .x14 .x13 (entries) (by decide) (by decide) (by decide)).trans read7_13
  have read8_14 : t8.regs.get? .x14 = some (entries) := state8.symm ▸ readAdvancedSame c.base 7 t7 .x14 (entries) (by decide)
  obtain ⟨t9, state9⟩ : ∃ t, t = writeAdvanced c.base 8 t8 .x15 stride := ⟨_, rfl⟩
  have mem9 : t9.mem = s.mem :=
    (congrArg (·.mem) state9).trans mem8
  have step8 : ClosedSingle c p 8 t8 t9 := by
    rw [state9]
    apply closedLoad b stable8 image8 8 pc8 1416 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      c.state c.strideField rfl ⟨rfl, .inr (.inr (.inr (.inr rfl)))⟩ stride (by unfold stride word Placement.view; rw [mem8])
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans read8_10
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable9 : Stable p s t9 := state9.symm ▸ stable_write stable8 c.base 8 .x15 stride (by decide)
  have image9 : ImageMapped (p.view t9) c.base :=
    state9.symm ▸ imageAfterWrite (p := p) (t := t8) 8 .x15 stride image8
  have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := by
    change Observation.mk _ _ ((t8.regs.get? .x10).map fun p => (p + 1416#64, 8)) = _
    rw [read8_10]
    rfl
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [state9, ← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  have read9_11 : t9.regs.get? .x11 = some (c.output 0) := state9.symm ▸ (readAdvancedOther c.base 8 t8 .x15 .x11 (stride) (by decide) (by decide) (by decide)).trans read8_11
  have read9_12 : t9.regs.get? .x12 = some (used) := state9.symm ▸ (readAdvancedOther c.base 8 t8 .x15 .x12 (stride) (by decide) (by decide) (by decide)).trans read8_12
  have read9_13 : t9.regs.get? .x13 = some (row) := state9.symm ▸ (readAdvancedOther c.base 8 t8 .x15 .x13 (stride) (by decide) (by decide) (by decide)).trans read8_13
  have read9_14 : t9.regs.get? .x14 = some (entries) := state9.symm ▸ (readAdvancedOther c.base 8 t8 .x15 .x14 (stride) (by decide) (by decide) (by decide)).trans read8_14
  have read9_15 : t9.regs.get? .x15 = some (stride) := state9.symm ▸ readAdvancedSame c.base 8 t8 .x15 (stride) (by decide)
  obtain ⟨t10, state10⟩ : ∃ t, t = writeAdvanced c.base 9 t9 .x15 relative := ⟨_, rfl⟩
  have mem10 : t10.mem = s.mem :=
    (congrArg (·.mem) state10).trans mem9
  have step9 : ClosedSingle c p 9 t9 t10 := by
    rw [state10]
    apply closedWrite b stable9 image9 9 pc9 .x15 relative (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok row m := by
      have known : m.regs.get? .x13 = some row := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read9_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read15 : (rX_bits (.Regidx 15)).run m = .ok stride m := by
      have known : m.regs.get? .x15 = some stride := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x15 ≠ .nextPC)).trans read9_15
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    change (execute_MUL (.Regidx 15) (.Regidx 13) (.Regidx 15)
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run m = _
    exact ShellSize.RISCV64.execute_multiply m (.Regidx 13) (.Regidx 15) (.Regidx 15)
      row stride (put m .x15 relative) read13 read15 rfl
  have stable10 : Stable p s t10 := state10.symm ▸ stable_write stable9 c.base 9 .x15 relative (by decide)
  have image10 : ImageMapped (p.view t10) c.base :=
    state10.symm ▸ imageAfterWrite (p := p) (t := t9) 9 .x15 relative image9
  have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := rfl
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [state10, ← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  have read10_11 : t10.regs.get? .x11 = some (c.output 0) := state10.symm ▸ (readAdvancedOther c.base 9 t9 .x15 .x11 (relative) (by decide) (by decide) (by decide)).trans read9_11
  have read10_12 : t10.regs.get? .x12 = some (used) := state10.symm ▸ (readAdvancedOther c.base 9 t9 .x15 .x12 (relative) (by decide) (by decide) (by decide)).trans read9_12
  have read10_13 : t10.regs.get? .x13 = some (row) := state10.symm ▸ (readAdvancedOther c.base 9 t9 .x15 .x13 (relative) (by decide) (by decide) (by decide)).trans read9_13
  have read10_14 : t10.regs.get? .x14 = some (entries) := state10.symm ▸ (readAdvancedOther c.base 9 t9 .x15 .x14 (relative) (by decide) (by decide) (by decide)).trans read9_14
  have read10_15 : t10.regs.get? .x15 = some (relative) := state10.symm ▸ readAdvancedSame c.base 9 t9 .x15 (relative) (by decide)
  obtain ⟨t11, state11⟩ : ∃ t, t = writeAdvanced c.base 10 t10 .x14 position := ⟨_, rfl⟩
  have mem11 : t11.mem = s.mem :=
    (congrArg (·.mem) state11).trans mem10
  have step10 : ClosedSingle c p 10 t10 t11 := by
    rw [state11]
    apply closedWrite b stable10 image10 10 pc10 .x14 position (by decide)
    intro m regs
    have read15 : (rX_bits (.Regidx 15)).run m = .ok relative m := by
      have known : m.regs.get? .x15 = some relative := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x15 ≠ .nextPC)).trans read10_15
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
        exact run_read m .x15 _ known
    have read14 : (rX_bits (.Regidx 14)).run m = .ok entries m := by
      have known : m.regs.get? .x14 = some entries := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)).trans read10_14
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    change (execute_RTYPE (.Regidx 15) (.Regidx 14) (.Regidx 14) .ADD).run m = _
    exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 15) (.Regidx 14)
      entries relative (put m .x14 position) read14 read15 (by rw [BitVec.add_comm entries relative]; rfl)
  have stable11 : Stable p s t11 := state11.symm ▸ stable_write stable10 c.base 10 .x14 position (by decide)
  have image11 : ImageMapped (p.view t11) c.base :=
    state11.symm ▸ imageAfterWrite (p := p) (t := t10) 10 .x14 position image10
  have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := rfl
  have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
    rw [state11, ← next_pc c.base 10 11 (by decide)]
    exact read_put _ _ _
  have read11_11 : t11.regs.get? .x11 = some (c.output 0) := state11.symm ▸ (readAdvancedOther c.base 10 t10 .x14 .x11 (position) (by decide) (by decide) (by decide)).trans read10_11
  have read11_12 : t11.regs.get? .x12 = some (used) := state11.symm ▸ (readAdvancedOther c.base 10 t10 .x14 .x12 (position) (by decide) (by decide) (by decide)).trans read10_12
  have read11_13 : t11.regs.get? .x13 = some (row) := state11.symm ▸ (readAdvancedOther c.base 10 t10 .x14 .x13 (position) (by decide) (by decide) (by decide)).trans read10_13
  have read11_14 : t11.regs.get? .x14 = some (position) := state11.symm ▸ readAdvancedSame c.base 10 t10 .x14 (position) (by decide)
  obtain ⟨t12, state12⟩ : ∃ t, t = writeAdvanced c.base 11 t11 .x12 negUsed := ⟨_, rfl⟩
  have mem12 : t12.mem = s.mem :=
    (congrArg (·.mem) state12).trans mem11
  have step11 : ClosedSingle c p 11 t11 t12 := by
    rw [state12]
    apply closedWrite b stable11 image11 11 pc11 .x12 negUsed (by decide)
    intro m regs
    have read0 : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := by
      rfl
    have read12 : (rX_bits (.Regidx 12)).run m = .ok used m := by
      have known : m.regs.get? .x12 = some used := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans read11_12
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_RTYPE (.Regidx 12) (.Regidx 0) (.Regidx 12) .SUB).run m = _
    exact ShellRoom.RISCV64.execute_sub m (put m .x12 negUsed)
      (.Regidx 0) (.Regidx 12) (.Regidx 12) 0 used read0 read12
      (by erw [show (0#64 : BitVec 64) - used = negUsed from BitVec.zero_sub used]; rfl)
  have stable12 : Stable p s t12 := state12.symm ▸ stable_write stable11 c.base 11 .x12 negUsed (by decide)
  have image12 : ImageMapped (p.view t12) c.base :=
    state12.symm ▸ imageAfterWrite (p := p) (t := t11) 11 .x12 negUsed image11
  have event11 : observe c.base (siteAt 11) t11 = expectedEvent c 11 := rfl
  have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by
    rw [state12, ← next_pc c.base 11 12 (by decide)]
    exact read_put _ _ _
  have read12_11 : t12.regs.get? .x11 = some (c.output 0) := state12.symm ▸ (readAdvancedOther c.base 11 t11 .x12 .x11 (negUsed) (by decide) (by decide) (by decide)).trans read11_11
  have read12_12 : t12.regs.get? .x12 = some (negUsed) := state12.symm ▸ readAdvancedSame c.base 11 t11 .x12 (negUsed) (by decide)
  have read12_13 : t12.regs.get? .x13 = some (row) := state12.symm ▸ (readAdvancedOther c.base 11 t11 .x12 .x13 (negUsed) (by decide) (by decide) (by decide)).trans read11_13
  have read12_14 : t12.regs.get? .x14 = some (position) := state12.symm ▸ (readAdvancedOther c.base 11 t11 .x12 .x14 (negUsed) (by decide) (by decide) (by decide)).trans read11_14
  obtain ⟨t13, state13⟩ : ∃ t, t = writeAdvanced c.base 12 t12 .x12 mask := ⟨_, rfl⟩
  have mem13 : t13.mem = s.mem :=
    (congrArg (·.mem) state13).trans mem12
  have step12 : ClosedSingle c p 12 t12 t13 := by
    rw [state13]
    apply closedWrite b stable12 image12 12 pc12 .x12 mask (by decide)
    intro m regs
    have read12 : (rX_bits (.Regidx 12)).run m = .ok negUsed m := by
      have known : m.regs.get? .x12 = some negUsed := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans read12_12
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    change (execute_SHIFTIOP 63 (.Regidx 12) (.Regidx 12) .SRAI).run m = _
    exact execute_srai63 m (put m .x12 mask) (.Regidx 12) (.Regidx 12) negUsed read12 rfl
  have stable13 : Stable p s t13 := state13.symm ▸ stable_write stable12 c.base 12 .x12 mask (by decide)
  have image13 : ImageMapped (p.view t13) c.base :=
    state13.symm ▸ imageAfterWrite (p := p) (t := t12) 12 .x12 mask image12
  have event12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := rfl
  have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
    rw [state13, ← next_pc c.base 12 13 (by decide)]
    exact read_put _ _ _
  have read13_11 : t13.regs.get? .x11 = some (c.output 0) := state13.symm ▸ (readAdvancedOther c.base 12 t12 .x12 .x11 (mask) (by decide) (by decide) (by decide)).trans read12_11
  have read13_12 : t13.regs.get? .x12 = some (mask) := state13.symm ▸ readAdvancedSame c.base 12 t12 .x12 (mask) (by decide)
  have read13_13 : t13.regs.get? .x13 = some (row) := state13.symm ▸ (readAdvancedOther c.base 12 t12 .x12 .x13 (mask) (by decide) (by decide) (by decide)).trans read12_13
  have read13_14 : t13.regs.get? .x14 = some (position) := state13.symm ▸ (readAdvancedOther c.base 12 t12 .x12 .x14 (mask) (by decide) (by decide) (by decide)).trans read12_14
  obtain ⟨t14, state14⟩ : ∃ t, t = writeAdvanced c.base 13 t13 .x14 byteOffset := ⟨_, rfl⟩
  have mem14 : t14.mem = s.mem :=
    (congrArg (·.mem) state14).trans mem13
  have step13 : ClosedSingle c p 13 t13 t14 := by
    rw [state14]
    apply closedWrite b stable13 image13 13 pc13 .x14 byteOffset (by decide)
    intro m regs
    have read14 : (rX_bits (.Regidx 14)).run m = .ok position m := by
      have known : m.regs.get? .x14 = some position := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)).trans read13_14
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    have read12 : (rX_bits (.Regidx 12)).run m = .ok mask m := by
      have known : m.regs.get? .x12 = some mask := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans read13_12
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    rw [← result_eq]
    change (execute_RTYPE (.Regidx 12) (.Regidx 14) (.Regidx 14) .AND).run m = _
    exact ShellRoom.RISCV64.execute_and m (put m .x14 (position &&& mask))
      (.Regidx 14) (.Regidx 12) (.Regidx 14) position mask read14 read12 rfl
  have stable14 : Stable p s t14 := state14.symm ▸ stable_write stable13 c.base 13 .x14 byteOffset (by decide)
  have image14 : ImageMapped (p.view t14) c.base :=
    state14.symm ▸ imageAfterWrite (p := p) (t := t13) 13 .x14 byteOffset image13
  have event13 : observe c.base (siteAt 13) t13 = expectedEvent c 13 := rfl
  have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
    rw [state14, ← next_pc c.base 13 14 (by decide)]
    exact read_put _ _ _
  have read14_11 : t14.regs.get? .x11 = some (c.output 0) := state14.symm ▸ (readAdvancedOther c.base 13 t13 .x14 .x11 (byteOffset) (by decide) (by decide) (by decide)).trans read13_11
  have read14_12 : t14.regs.get? .x12 = some (mask) := state14.symm ▸ (readAdvancedOther c.base 13 t13 .x14 .x12 (byteOffset) (by decide) (by decide) (by decide)).trans read13_12
  have read14_13 : t14.regs.get? .x13 = some (row) := state14.symm ▸ (readAdvancedOther c.base 13 t13 .x14 .x13 (byteOffset) (by decide) (by decide) (by decide)).trans read13_13
  have read14_14 : t14.regs.get? .x14 = some (byteOffset) := state14.symm ▸ readAdvancedSame c.base 13 t13 .x14 (byteOffset) (by decide)
  obtain ⟨t15, state15⟩ : ∃ t, t = writeAdvanced c.base 14 t14 .x13 resultIndex := ⟨_, rfl⟩
  have mem15 : t15.mem = s.mem :=
    (congrArg (·.mem) state15).trans mem14
  have step14 : ClosedSingle c p 14 t14 t15 := by
    rw [state15]
    apply closedWrite b stable14 image14 14 pc14 .x13 resultIndex (by decide)
    intro m regs
    have read13 : (rX_bits (.Regidx 13)).run m = .ok row m := by
      have known : m.regs.get? .x13 = some row := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read14_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    have read12 : (rX_bits (.Regidx 12)).run m = .ok mask m := by
      have known : m.regs.get? .x12 = some mask := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans read14_12
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    rw [← index_eq]
    change (execute_RTYPE (.Regidx 12) (.Regidx 13) (.Regidx 13) .AND).run m = _
    exact ShellRoom.RISCV64.execute_and m (put m .x13 (row &&& mask))
      (.Regidx 13) (.Regidx 12) (.Regidx 13) row mask read13 read12 rfl
  have stable15 : Stable p s t15 := state15.symm ▸ stable_write stable14 c.base 14 .x13 resultIndex (by decide)
  have image15 : ImageMapped (p.view t15) c.base :=
    state15.symm ▸ imageAfterWrite (p := p) (t := t14) 14 .x13 resultIndex image14
  have event14 : observe c.base (siteAt 14) t14 = expectedEvent c 14 := rfl
  have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
    rw [state15, ← next_pc c.base 14 15 (by decide)]
    exact read_put _ _ _
  have read15_11 : t15.regs.get? .x11 = some (c.output 0) := state15.symm ▸ (readAdvancedOther c.base 14 t14 .x13 .x11 (resultIndex) (by decide) (by decide) (by decide)).trans read14_11
  have read15_13 : t15.regs.get? .x13 = some (resultIndex) := state15.symm ▸ readAdvancedSame c.base 14 t14 .x13 (resultIndex) (by decide)
  have read15_14 : t15.regs.get? .x14 = some (byteOffset) := state15.symm ▸ (readAdvancedOther c.base 14 t14 .x13 .x14 (resultIndex) (by decide) (by decide) (by decide)).trans read14_14
  obtain ⟨t16, state16⟩ : ∃ t, t = stored c.base (p.physical (c.output 0)) byteOffset 15 t15 := ⟨_, rfl⟩
  have step15 : ClosedSingle c p 15 t15 t16 := by
    rw [state16]
    apply closedStore b stable15 image15 15 pc15 0 (.Regidx 14) (.Regidx 11) 0
      rfl (by change c.output 0 + 0#64 = c.output 0; exact BitVec.add_zero _) byteOffset
    · intro m regs
      have known : m.regs.get? .x11 = some (c.output 0) := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)).trans read15_11
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m regs
      have known : m.regs.get? .x14 = some byteOffset := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)).trans read15_14
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
  have stable16 : Stable p s t16 := state16.symm ▸ stable_stored b stable15 15 0 byteOffset
  have image16 : ImageMapped (p.view t16) c.base := state16.symm ▸ image_stored b image15 15 0 byteOffset
  have event15 : observe c.base (siteAt 15) t15 = expectedEvent c 15 := by
    change Observation.mk _ _ ((t15.regs.get? .x11).map fun p => (p, 8)) = _
    rw [(stable15.1.registers .x11 rfl).trans argOutput]
    rfl
  have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
    rw [state16, ← next_pc c.base 15 16 (by decide)]
    exact read_put _ _ _
  have read16_11 : t16.regs.get? .x11 = some (c.output 0) := state16.symm ▸ (readStored _ _ _ 15 t15 .x11 (by decide) (by decide)).trans read15_11
  have read16_13 : t16.regs.get? .x13 = some (resultIndex) := state16.symm ▸ (readStored _ _ _ 15 t15 .x13 (by decide) (by decide)).trans read15_13
  obtain ⟨t17, state17⟩ : ∃ t, t = stored c.base (p.physical (c.output 1)) resultIndex 16 t16 := ⟨_, rfl⟩
  have step16 : ClosedSingle c p 16 t16 t17 := by
    rw [state17]
    apply closedStore b stable16 image16 16 pc16 1 (.Regidx 13) (.Regidx 11) 8
      rfl b.adjacentOutput resultIndex
    · intro m regs
      have known : m.regs.get? .x11 = some (c.output 0) := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)).trans read16_11
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m regs
      have known : m.regs.get? .x13 = some resultIndex := by
        rw [regs]
        exact (read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)).trans read16_13
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
  have stable17 : Stable p s t17 := state17.symm ▸ stable_stored b stable16 16 1 resultIndex
  have image17 : ImageMapped (p.view t17) c.base := state17.symm ▸ image_stored b image16 16 1 resultIndex
  have event16 : observe c.base (siteAt 16) t16 = expectedEvent c 16 := by
    change Observation.mk _ _ ((t16.regs.get? .x11).map fun p => (p + 8, 8)) = _
    rw [(stable16.1.registers .x11 rfl).trans argOutput]
    change Observation.mk _ _ (some (c.output 0 + 8, 8)) = _
    rw [b.adjacentOutput]
    rfl
  have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by
    rw [state17, ← next_pc c.base 16 17 (by decide)]
    exact read_put _ _ _
  obtain ⟨t18, state18⟩ : ∃ t, t = writeAdvanced c.base 17 t17 .x10 0 := ⟨_, rfl⟩
  have step17 : ClosedSingle c p 17 t17 t18 := by
    rw [state18]
    apply closedWrite b stable17 image17 17 pc17 .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stable18 : Stable p s t18 := state18.symm ▸ stable_write stable17 c.base 17 .x10 0 (by decide)
  have image18 : ImageMapped (p.view t18) c.base :=
    state18.symm ▸ imageAfterWrite (p := p) (t := t17) 17 .x10 0 image17
  have event17 : observe c.base (siteAt 17) t17 = expectedEvent c 17 := rfl
  have pc18 : t18.regs.get? .PC = some (sitePC c.base 18) := by
    rw [state18, ← next_pc c.base 17 18 (by decide)]
    exact read_put _ _ _
  have read18_10 : t18.regs.get? .x10 = some (0) := state18.symm ▸ readAdvancedSame c.base 17 t17 .x10 (0) (by decide)
  obtain ⟨t19, state19⟩ : ∃ t, t = jumpAdvanced c.base 18 t18 c.stop := ⟨_, rfl⟩
  have step18 : ClosedSingle c p 18 t18 t19 := by
    rw [state19]
    apply closedJump b stable18 image18 18 pc18 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 18) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 18)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2.1⟩
  have stable19 : Stable p s t19 := state19.symm ▸ stable_branch stable18 c.base 18 c.stop
  have event18 : observe c.base (siteAt 18) t18 = expectedEvent c 18 := rfl
  have pc19 : t19.regs.get? .PC = some c.stop := by rw [state19]; exact read_put _ _ _
  have read19_10 : t19.regs.get? .x10 = some (0) := state19.symm ▸ (readJumped _ 18 t18 c.stop .x10 (by decide) (by decide)).trans read18_10
  have tail := step10.cons <| step11.cons <| step12.cons <| step13.cons <| step14.cons <|
    step15.cons <| step16.cons <| step17.cons <| step18.cons <| .done t19 pc19
  have retire := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <|
    step5.cons <| step6.cons <| step7.cons <| step8.cons <| step9.cons <| tail
  rw [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10,
    event11, event12, event13, event14, event15, event16, event17, event18] at retire
  refine ⟨t19, retire, stable19, read19_10, ?_⟩
  have firstStore : t16.mem = (patchWord s (p.physical (c.output 0)) byteOffset).mem := by
    rw [state16, storeMemory]
    exact patchWord_mem_congr _ _ _ _ mem15
  have secondStore : t17.mem = (resultState c p s).mem := by
    rw [state17, storeMemory, resultState]
    exact patchWord_mem_congr _ _ _ _ firstStore
  rw [state19, state18]
  exact secondStore

end Libp2p.McTail.RISCV64
