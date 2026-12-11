import Proofs.StreamIndexRISCV64Boundary
import Proofs.StreamIndexRISCV64Steps
import Proofs.StreamIndexReference
import Proofs.ShellRoomRISCV64Steps
import Proofs.StreamIndexRISCV64Interleavings

namespace Libp2p.StreamIndex.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_addi)
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 13)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 13) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 13}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u) :
    Single c i t u := by
  obtain ⟨compressed, landing, mul, _, mulOnly⟩ := b.profile t stable
  obtain ⟨wide, lower, upper⟩ := stable.site_grants b i
  have outside : t.regs.get? .PC ≠ some c.stop := by
    rw [pc]
    intro h
    exact b.returnOutside _ (siteAt_mem i) (Option.some.inj h)
  exact ⟨pc, outside, fetch_site loaded b.even compressed (siteAt_mem i) pc wide lower upper,
    decoded_with_extensions t compressed landing mul mulOnly (siteAt_mem i), retired⟩

private theorem writeStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (b : Boundary c p s) {address : Address} (readable : Readable c address) :
    address.toNat % 8 = 0 := by
  rcases readable with rfl | rfl
  · exact b.inputAligned
  · exact aligned_sum _ _ b.stateAligned rfl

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

theorem prepared_regs_peers (base : Address) (i : Fin 13) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 13) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 13} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 13} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (b : Boundary c p s) (stable : Stable p s t) (same : t.mem = s.mem)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (disp : BitVec 12) (src dst : regidx) (r : Register) (different : .nextPC ≠ r)
    (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (sum : pointer + sign_extend (m := 64) disp = address)
    (grant : Readable c address) (value : Address) (data : word p s address = value)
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
  have physical := (b.read m stableM address grant).ordinary
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := b.dataProfile m stableM
  have access := input_vmem_from_RAM status mode atStatus mp user trans physical
    (readable_aligned b grant) src (readReg m (prepared_regs_peers c.base i t writes))
    sum (b.readUnmasked m stableM address grant)
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w member => (safe w member).2.2.1 address grant
  have cell : mappedBytes (p.view m) address 8 = value := by
    change mappedBytes (p.view u) address 8 = _
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart, MemStable.view same]
    exact data
  rw [cell] at access
  have effect := execute_load m disp src dst value _ (writeReg m) access
  have semantics : (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r rValue) := by
    rw [shape]
    exact effect
  have step := writeStep b stable' image' i pc' r rValue different semantics
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

private theorem writeOutput {s : Machine} {address physical value : Address}
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (read : (rX_bits (.Regidx 12#5)).run s = .ok address s) :
    (vmem_write (.Regidx 12#5) 0#64 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  open Sail.ConcurrencyInterfaceV1.PreSail in
  have unmasked := ram.unmasked
  have writes := Libp2p.VarintLength.RISCV64.virtualWordWrite ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

set_option linter.unusedSimpArgs false in
private theorem suffix {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 10)) (value : Address)
    (out : t.regs.get? .x12 = some c.output) (register : t.regs.get? .x10 = some value)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) t (([10, 11, 12] : List (Fin 13)).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord t (p.physical c.output) value).mem := by
  let u := stored c.base (p.physical c.output) value t
  let v := writeAdvanced c.base 11 u .x10 0#64
  let f := jumpAdvanced c.base 12 v c.stop
  let m := prepared c.base 10 t
  have stableM := stable.put .nextPC (sequentialTarget c.base 10) rfl
  have step5 : ClosedSingle c p 10 t u := by
    intro writes safe
    obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
    let w := applyPeerWrites t writes
    let before := prepared c.base 10 w
    have stableBefore := stable'.put .nextPC (sequentialTarget c.base 10) rfl
    have readOut : (rX_bits (.Regidx 12)).run before = .ok c.output before := by
      have known : before.regs.get? .x12 = some c.output := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using out
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x12 c.output known]
    have readV : (rX_bits (.Regidx 10)).run before = .ok value before := by
      have known : before.regs.get? .x10 = some value := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using register
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x10 value known]
    have storeEffect := execute_store_value before _ value
      readV (writeOutput (b.write before stableBefore) b.outputAligned readOut)
    have pc' : w.regs.get? .PC = some (sitePC c.base 10) := by
      simpa only [w, applyPeerWrites_regs] using pc
    have each := retire_site (siteAt_mem 10) (sitePC c.base 10) (sequentialTarget c.base 10) pc'
      storeEffect (read_put _ _ _)
    have step := (one b stable' image' pc' each).step
    have apart : ∀ z ∈ writes, ∀ i < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 i :=
      fun z member => (safe z member).2.2.2.1
    simpa only [w, before, u, observe_peers, stored, prepared, put_peers,
      patchWord_commute_peers _ _ _ writes apart] using step
  have stableU := (stable_patch b stableM value).put .PC (sequentialTarget c.base 10) rfl
  have imageU := image_patched (t := m) b loaded value
  have pcU : u.regs.get? .PC = some (sitePC c.base 11) := by
    rw [← next_pc c.base 10 11 (by decide)]
    exact read_put _ _ _
  have step6 : ClosedSingle c p 11 u v := closedWrite b stableU imageU 11 pcU .x10 0 (by decide)
    (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableV := stable_write stableU c.base 11 .x10 0 (by decide)
  have pcV : v.regs.get? .PC = some (sitePC c.base 12) := by
    rw [← next_pc c.base 11 12 (by decide)]
    exact read_put _ _ _
  have step7 : ClosedSingle c p 12 v f := by
    apply closedJump b stableV imageU 12 pcV c.stop
    intro m stablePrepared regs
    have profile := b.profile m stablePrepared
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 12) := by
      rw [regs]
      exact read_put _ _ _
    exact Libp2p.VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 12)
      linkM next b.returnEven ⟨profile.1, profile.2.1⟩
  have edge5 : observe c.base (siteAt 10) t = expectedEvent c 10 := by
    change Observation.mk _ _ ((t.regs.get? .x12).map fun q => (q, 8)) = _
    rw [out]
    rfl
  have edge6 : observe c.base (siteAt 11) u = expectedEvent c 11 := rfl
  have edge7 : observe c.base (siteAt 12) v = expectedEvent c 12 := rfl
  have retire := step5.cons (step6.cons (step7.cons (.done f (read_put _ _ _))))
  rw [edge5, edge6, edge7] at retire
  refine ⟨f, retire, stable_branch stableV c.base 12 c.stop, ?_, ?_⟩
  · simp (disch := decide) only [f, v, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  · exact patchWord_mem_congr m t _ _ rfl





set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
private theorem loadReciprocal {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 2)) (offset start : Address)
    (knownIndex : t.regs.get? .x11 = some offset) (knownStart : t.regs.get? .x10 = some start) :
    ∃ next, Stable p s next ∧ next.mem = t.mem ∧
    next.regs.get? .PC = some (sitePC c.base 7) ∧
    next.regs.get? .x10 = some (offset - start) ∧ next.regs.get? .x13 = some 0x1d37a6f4e#64 ∧
    (∀ tail final,
      ClosedExecution c.base c.stop (PeerSafe c p) next tail final →
      ClosedExecution c.base c.stop (PeerSafe c p) t
        (([2, 3, 4, 5, 6] : List (Fin 13)).map (expectedEvent c) ++ tail) final) := by
  let delta := offset - start
  let factor : Address := 0x1d37a6f4e
  let t3 := writeAdvanced c.base 2 t .x10 delta
  have step2 : ClosedSingle c p 2 t t3 := by
    apply closedWrite b stable loaded 2 pc .x10 delta (by decide)
    intro u regs
    apply Libp2p.ShellRoom.RISCV64.execute_sub (x := offset) (y := start)
    · have known : u.regs.get? .x11 = some offset := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using knownIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · have known : u.regs.get? .x10 = some start := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using knownStart
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · rfl
  have stable3 := stable_write stable c.base 2 .x10 delta (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x13 0x1d3000
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 loaded 3 pc3 .x13 0x1d3000 (by decide)
    intro u _
    exact Libp2p.ShellSize.RISCV64.execute_lui u (.Regidx 13) 0x1d3 _ rfl
  have stable4 := stable_write stable3 c.base 3 .x13 0x1d3000 (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x13 0x1d37a7
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 loaded 4 pc4 .x13 0x1d37a7 (by decide)
    intro u regs
    apply execute_addi (value := 0x1d3000)
    · have known : u.regs.get? .x13 = some 0x1d3000 := by
        rw [regs]
        simp (disch := decide) only [t4, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · rfl
  have stable5 := stable_write stable4 c.base 4 .x13 0x1d37a7 (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x13 0x1d37a7000
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b stable5 loaded 5 pc5 .x13 0x1d37a7000 (by decide)
    intro u regs
    apply execute_slli12 (value := 0x1d37a7)
    · have known : u.regs.get? .x13 = some 0x1d37a7 := by
        rw [regs]
        simp (disch := decide) only [t5, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · rfl
  have stable6 := stable_write stable5 c.base 5 .x13 0x1d37a7000 (by decide)
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x13 factor
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedWrite b stable6 loaded 6 pc6 .x13 factor (by decide)
    intro u regs
    apply execute_addi (value := 0x1d37a7000)
    · have known : u.regs.get? .x13 = some 0x1d37a7000 := by
        rw [regs]
        simp (disch := decide) only [t6, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · rfl
  have stable7 := stable_write stable6 c.base 6 .x13 factor (by decide)
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  have difference : t7.regs.get? .x10 = some (offset - start) := by
    simp (disch := decide) only [delta, t7, t6, t5, t4, t3, writeAdvanced, prepared, finishAt,
      read_put_other, read_put]
  have reciprocal : t7.regs.get? .x13 = some factor := by
    simp (disch := decide) only [t7, writeAdvanced, prepared, finishAt, read_put_other, read_put]
  refine ⟨t7, stable7, rfl, pc7, difference, reciprocal, ?_⟩
  intro tail final rest
  exact step2.cons (step3.cons (step4.cons (step5.cons (step6.cons rest))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
private theorem computeIndex {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 7)) (delta factor : Address)
    (knownDelta : t.regs.get? .x10 = some delta) (knownFactor : t.regs.get? .x13 = some factor) :
    ∃ next, Stable p s next ∧ next.mem = t.mem ∧
    next.regs.get? .PC = some (sitePC c.base 10) ∧
    next.regs.get? .x10 = some (((delta * factor) <<< (27 : Nat)) >>> (32 : Nat)) ∧
    (∀ tail final,
      ClosedExecution c.base c.stop (PeerSafe c p) next tail final →
      ClosedExecution c.base c.stop (PeerSafe c p) t
        (([7, 8, 9] : List (Fin 13)).map (expectedEvent c) ++ tail) final) := by
  let product := delta * factor
  let shifted := product <<< (27 : Nat)
  let index := shifted >>> (32 : Nat)
  let t8 := writeAdvanced c.base 7 t .x10 product
  have step7 : ClosedSingle c p 7 t t8 := by
    apply closedWrite b stable loaded 7 pc .x10 product (by decide)
    intro u regs
    apply execute_multiply (x := delta) (y := factor)
    · have known : u.regs.get? .x10 = some delta := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using knownDelta
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · have known : u.regs.get? .x13 = some factor := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using knownFactor
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · rfl
  have stable8 := stable_write stable c.base 7 .x10 product (by decide)
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced c.base 8 t8 .x10 shifted
  have step8 : ClosedSingle c p 8 t8 t9 := by
    apply closedWrite b stable8 loaded 8 pc8 .x10 shifted (by decide)
    intro u regs
    apply Libp2p.Handle.RISCV64.execute_slli (amount := 27) (value := product) (supported := Or.inl rfl)
    · have known : u.regs.get? .x10 = some product := by
        rw [regs]
        simp (disch := decide) only [t8, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · rfl
  have stable9 := stable_write stable8 c.base 8 .x10 shifted (by decide)
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced c.base 9 t9 .x10 index
  have step9 : ClosedSingle c p 9 t9 t10 := by
    apply closedWrite b stable9 loaded 9 pc9 .x10 index (by decide)
    intro u regs
    apply Libp2p.Handle.RISCV64.execute_srli (value := shifted)
    · have known : u.regs.get? .x10 = some shifted := by
        rw [regs]
        simp (disch := decide) only [t9, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · rfl
  have stable10 := stable_write stable9 c.base 9 .x10 index (by decide)
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  have computed : t10.regs.get? .x10 = some index := by
    simp (disch := decide) only [t10, writeAdvanced, finishAt, read_put_other, read_put]
  refine ⟨t10, stable10, rfl, pc10, computed, ?_⟩
  intro tail final rest
  exact step7.cons (step8.cons (step9.cons rest))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (argIndex : s.regs.get? .x11 = some c.input)
    (argOutput : s.regs.get? .x12 = some c.output)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s (path.map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord s (p.physical c.output) (c.result p s)).mem := by
  let offset := c.inputOffset p s
  let start := c.start p s
  let delta := offset - start
  let factor : Address := 0x1d37a6f4e
  let product := delta * factor
  let shifted := product <<< (27 : Nat)
  let index := shifted >>> (32 : Nat)
  have correct : index = c.result p s := by
    rw [show index = (product.extractLsb' 5 32).setWidth 64 from shift_extract product]
    exact machineIndex _ _ b.layout b.offsetValid
  have stable0 := Stable.refl p s
  let t1 := writeAdvanced c.base 0 s .x11 offset
  have step0 : ClosedSingle c p 0 s t1 := by
    apply closedLoad b stable0 rfl loaded 0 pc0 0 (.Regidx 11) (.Regidx 11)
      .x11 (by decide) rfl c.input c.input (by change c.input + 0#64 = _; simp)
      (.inl rfl) offset rfl
    · intro u regs
      have known : u.regs.get? .x11 = some c.input := by
        rw [regs]
        simpa (disch := decide) only [prepared, read_put_other] using argIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · intro u
      rfl
  have stable1 := stable_write stable0 c.base 0 .x11 offset (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x10 start
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedLoad b stable1 rfl loaded 1 pc1 1312 (.Regidx 10) (.Regidx 10)
      .x10 (by decide) rfl c.state c.tableField rfl (.inr rfl) start rfl
    · intro u regs
      have known : u.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t1, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · intro u
      rfl
  have stable2 := stable_write stable1 c.base 1 .x10 start (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  have readOffset : t2.regs.get? .x11 = some offset := by
    simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have readStart : t2.regs.get? .x10 = some start := by
    simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  obtain ⟨t7, stable7, same7, pc7, knownDelta, knownFactor, convert⟩ :=
    loadReciprocal b stable2 loaded pc2 offset start readOffset readStart
  have load7 : ImageMapped (p.view t7) c.base := by
    rw [MemStable.view same7]
    exact loaded
  obtain ⟨t10, stable10, same10, pc10, computed, extract⟩ :=
    computeIndex b stable7 load7 pc7 delta factor knownDelta knownFactor
  have load10 : ImageMapped (p.view t10) c.base := by
    rw [MemStable.view same10]
    exact load7
  have output : t10.regs.get? .x12 = some c.output := (stable10.1.registers .x12 rfl).trans argOutput
  obtain ⟨f, tail, kept, zero, memory⟩ := suffix b stable10 load10 pc10 index output computed link
  have e0 : observe c.base (siteAt 0) s = expectedEvent c 0 := by
    change Observation.mk _ _ ((s.regs.get? .x11).map fun address => (address, 8)) = _
    rw [argIndex]
    rfl
  have e1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map fun address => (address + 1312#64, 8)) = _
    have kept : t1.regs.get? .x10 = some c.state := by
      simpa (disch := decide) only [t1, writeAdvanced, prepared, finishAt, read_put_other] using argState
    rw [kept]
    rfl
  have run := step0.cons (step1.cons (convert _ _ (extract _ _ tail)))
  rw [e0, e1] at run
  refine ⟨f, run, kept, zero, ?_⟩
  rw [memory, correct]
  exact patchWord_mem_congr t10 s _ _ (same10.trans same7)

end Libp2p.StreamIndex.RISCV64
