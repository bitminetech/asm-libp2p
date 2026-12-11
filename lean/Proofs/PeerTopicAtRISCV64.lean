import Proofs.PeerTopicAtRISCV64Boundary
import Proofs.PeerTopicAtRISCV64Steps
import Proofs.PeerTopicAtRISCV64Interleavings

namespace Libp2p.PeerTopicAt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_addi)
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
    (b : Boundary c p s) {address : Address} (readable : Readable c address) :
    address.toNat % 8 = 0 := by
  rcases readable with rfl | rfl | rfl | rfl
  · exact b.inputAligned
  · exact aligned_sum _ _ b.inputAligned rfl
  · exact aligned_sum _ _ b.stateAligned rfl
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
    (b : Boundary c p s) (stable : Stable p s t) (same : t.mem = s.mem)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 11) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (pc : t.regs.get? .PC = some (sitePC c.base 8)) (value : Address)
    (out : t.regs.get? .x12 = some c.output) (register : t.regs.get? .x13 = some value)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) t (([8, 9, 10] : List (Fin 11)).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord t (p.physical c.output) value).mem := by
  let u := stored c.base (p.physical c.output) value t
  let v := writeAdvanced c.base 9 u .x10 0#64
  let f := jumpAdvanced c.base 10 v c.stop
  let m := prepared c.base 8 t
  have stableM := stable.put .nextPC (sequentialTarget c.base 8) rfl
  have step8 : ClosedSingle c p 8 t u := by
    intro writes safe
    obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
    let w := applyPeerWrites t writes
    let before := prepared c.base 8 w
    have stableBefore := stable'.put .nextPC (sequentialTarget c.base 8) rfl
    have readOut : (rX_bits (.Regidx 12)).run before = .ok c.output before := by
      have known : before.regs.get? .x12 = some c.output := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using out
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x12 c.output known]
    have readV : (rX_bits (.Regidx 13)).run before = .ok value before := by
      have known : before.regs.get? .x13 = some value := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using register
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x13 value known]
    have storeEffect := execute_store_value before _ value
      readV (writeOutput (b.write before stableBefore) b.outputAligned readOut)
    have pc' : w.regs.get? .PC = some (sitePC c.base 8) := by
      simpa only [w, applyPeerWrites_regs] using pc
    have each := retire_site (siteAt_mem 8) (sitePC c.base 8) (sequentialTarget c.base 8) pc'
      storeEffect (read_put _ _ _)
    have step := (one b stable' image' pc' each).step
    have apart : ∀ z ∈ writes, ∀ i < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 i :=
      fun z member => (safe z member).2.2.2.1
    simpa only [w, before, u, observe_peers, stored, prepared, put_peers,
      patchWord_commute_peers _ _ _ writes apart] using step
  have stableU := (stable_patch b stableM value).put .PC (sequentialTarget c.base 8) rfl
  have imageU := image_patched (t := m) b loaded value
  have pcU : u.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  have step9 : ClosedSingle c p 9 u v := closedWrite b stableU imageU 9 pcU .x10 0 (by decide)
    (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableV := stable_write stableU c.base 9 .x10 0 (by decide)
  have pcV : v.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  have step10 : ClosedSingle c p 10 v f := by
    apply closedJump b stableV imageU 10 pcV c.stop
    intro m stablePrepared regs
    have profile := b.profile m stablePrepared
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 10) := by
      rw [regs]
      exact read_put _ _ _
    exact Libp2p.VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 10)
      linkM next b.returnEven ⟨profile.1, profile.2.1⟩
  have edge8 : observe c.base (siteAt 8) t = expectedEvent c 8 := by
    change Observation.mk _ _ ((t.regs.get? .x12).map fun q => (q, 8)) = _
    rw [out]
    rfl
  have edge9 : observe c.base (siteAt 9) u = expectedEvent c 9 := rfl
  have edge10 : observe c.base (siteAt 10) v = expectedEvent c 10 := rfl
  have retire := step8.cons (step9.cons (step10.cons (.done f (read_put _ _ _))))
  rw [edge8, edge9, edge10] at retire
  refine ⟨f, retire, stable_branch stableV c.base 10 c.stop, ?_, ?_⟩
  · simp (disch := decide) only [f, v, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  · exact patchWord_mem_congr m t _ _ rfl





set_option maxRecDepth 6000 in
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
  let count := c.count p s
  let peer := c.peerIndex p s
  let topic := c.topicIndex p s
  let product := peer * count
  let rowIndex := product + topic
  let displacement := rowIndex <<< (6 : Nat)
  let start := c.start p s
  let offset := displacement + start
  have correct : offset = c.result p s := by
    change (rowIndex <<< (6 : Nat)) + start = _
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm _ start]
    exact scalarOffset _ _ _ _
  have stable0 := Stable.refl p s
  let t0 := s
  let t1 := writeAdvanced c.base 0 t0 .x13 count
  have step0 : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b stable0 rfl loaded 0 pc0 1352 (.Regidx 10) (.Regidx 13)
      .x13 (by decide) rfl c.state (c.topicCountAddress) rfl (.inr (.inr (.inl rfl))) count rfl
    · intro u regs
      have known : u.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · intro u
      rfl
  have stable1 := stable_write stable0 c.base 0 .x13 count (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x14 peer
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedLoad b stable1 rfl loaded 1 pc1 0 (.Regidx 11) (.Regidx 14)
      .x14 (by decide) rfl c.input (c.input) (by change c.input + 0#64 = _; simp) (.inl rfl) peer rfl
    · intro u regs
      have known : u.regs.get? .x11 = some c.input := by
        rw [regs]
        simpa (disch := decide) only [t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · intro u
      rfl
  have stable2 := stable_write stable1 c.base 1 .x14 peer (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x11 topic
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedLoad b stable2 rfl loaded 2 pc2 8 (.Regidx 11) (.Regidx 11)
      .x11 (by decide) rfl c.input (c.input + 8) rfl (.inr (.inl rfl)) topic rfl
    · intro u regs
      have known : u.regs.get? .x11 = some c.input := by
        rw [regs]
        simpa (disch := decide) only [t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · intro u
      rfl
  have stable3 := stable_write stable2 c.base 2 .x11 topic (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x13 product
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 loaded 3 pc3 .x13 product (by decide)
    intro u regs
    apply execute_multiply (x := peer) (y := count)
    · have known : u.regs.get? .x14 = some peer := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x14 _ known] <;>
        exact run_read u .x14 _ known
    · have known : u.regs.get? .x13 = some count := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · rfl
  have stable4 := stable_write stable3 c.base 3 .x13 product (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x13 rowIndex
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 loaded 4 pc4 .x13 rowIndex (by decide)
    intro u regs
    apply execute_add (x := product) (y := topic)
    · have known : u.regs.get? .x13 = some product := by
        rw [regs]
        simp (disch := decide) only [t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · have known : u.regs.get? .x11 = some topic := by
        rw [regs]
        simp (disch := decide) only [t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · rfl
  have stable5 := stable_write stable4 c.base 4 .x13 rowIndex (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x13 displacement
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b stable5 loaded 5 pc5 .x13 displacement (by decide)
    intro u regs
    apply execute_shift (a := rowIndex)
    · have known : u.regs.get? .x13 = some rowIndex := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
  have stable6 := stable_write stable5 c.base 5 .x13 displacement (by decide)
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x11 start
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedLoad b stable6 rfl loaded 6 pc6 1360 (.Regidx 10) (.Regidx 11)
      .x11 (by decide) rfl c.state (c.tableField) rfl (.inr (.inr (.inr rfl))) start rfl
    · intro u regs
      have known : u.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;>
        exact run_read u .x10 _ known
    · intro u
      rfl
  have stable7 := stable_write stable6 c.base 6 .x11 start (by decide)
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced c.base 7 t7 .x13 offset
  have step7 : ClosedSingle c p 7 t7 t8 := by
    apply closedWrite b stable7 loaded 7 pc7 .x13 offset (by decide)
    intro u regs
    apply execute_add (x := displacement) (y := start)
    · have known : u.regs.get? .x13 = some displacement := by
        rw [regs]
        simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x13 _ known] <;>
        exact run_read u .x13 _ known
    · have known : u.regs.get? .x11 = some start := by
        rw [regs]
        simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;>
        exact run_read u .x11 _ known
    · rfl
  have stable8 := stable_write stable7 c.base 7 .x13 offset (by decide)
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  have output : t8.regs.get? .x12 = some c.output := (stable8.1.registers .x12 rfl).trans argOutput
  have computed : t8.regs.get? .x13 = some offset := by
    simp (disch := decide) only [t8, writeAdvanced, finishAt, read_put_other, read_put]
  obtain ⟨f, tail, kept, zero, memory⟩ := suffix b stable8 loaded pc8 offset output computed link
  have e0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x10).map fun address => (address + 1352#64, 8)) = _
    have same : t0.regs.get? .x10 = some c.state := by
      simpa (disch := decide) only [t0, writeAdvanced, prepared, finishAt, read_put_other] using argState
    rw [same]
    rfl
  have e1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x11).map fun address => (address, 8)) = _
    have same : t1.regs.get? .x11 = some c.input := by
      simpa (disch := decide) only [t1, t0, writeAdvanced, prepared, finishAt, read_put_other] using argIndex
    rw [same]
    rfl
  have e2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := by
    change Observation.mk _ _ ((t2.regs.get? .x11).map fun address => (address + 8#64, 8)) = _
    have same : t2.regs.get? .x11 = some c.input := by
      simpa (disch := decide) only [t2, t1, t0, writeAdvanced, prepared, finishAt, read_put_other] using argIndex
    rw [same]
    rfl
  have e6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := by
    change Observation.mk _ _ ((t6.regs.get? .x10).map fun address => (address + 1360#64, 8)) = _
    have same : t6.regs.get? .x10 = some c.state := by
      simpa (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, writeAdvanced, prepared, finishAt, read_put_other] using argState
    rw [same]
    rfl
  have run := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <| step5.cons <| step6.cons <| step7.cons tail
  rw [e0, e1, e2, e6] at run
  refine ⟨f, run, kept, zero, ?_⟩
  rw [memory, correct]
  exact patchWord_mem_congr t8 s _ _ rfl

end Libp2p.PeerTopicAt.RISCV64
