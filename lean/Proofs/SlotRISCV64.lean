import Proofs.SlotRISCV64Boundary
import Proofs.SlotRISCV64Steps
import Proofs.SlotReference
import Proofs.SlotRISCV64Interleavings

namespace Libp2p.Slot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM execute_bgeu)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_addi execute_beqz)
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 22)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 22) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 22}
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
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) .nextPC target)) :
    Single c i t (jumpAdvanced c.base i t target) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) target pc semantic (read_put _ _ _)

private theorem fallStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (semantic : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (prepared c.base i t)) :
    Single c i t (fallthrough c.base i t) := by
  apply one b stable loaded pc
  exact retire_site (siteAt_mem i) (sitePC c.base i) _ pc semantic (read_put _ _ _)

private theorem aligned_sum (a b : Address) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  have mod8 (n : Nat) : n % 2^64 % 8 = n % 8 := Nat.mod_mod_of_dvd _ (by decide)
  rw [mod8, Nat.add_mod, ha, hb]

private theorem readable_aligned {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) {address : Address} (readable : Readable c address) :
    address.toNat % 8 = 0 := by
  rcases readable with rfl | rfl | rfl | rfl | ⟨offset, _, aligned, rfl⟩
  · exact b.inputAligned
  · exact b.descriptorAligned
  · exact aligned_sum _ _ b.descriptorAligned rfl
  · exact aligned_sum _ _ b.descriptorAligned rfl
  · apply aligned_sum _ _ b.stateAligned
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]

private theorem header_readable {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (range : low32 (c.handle p s) < countWord c.table) :
    Readable c (c.state + offsetWord c.table (c.handle p s)) := by
  have inside : Handle.index (c.handle p s) < c.table.count := by
    rw [BitVec.lt_def, low32_nat, countWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (count_lt_word b.valid)] at range
    exact range
  have index : low32 (c.handle p s) = BitVec.ofNat 64 (Handle.index (c.handle p s)) := by
    rw [← low32_nat]; exact (BitVec.ofNat_toNat 64 _).symm
  rw [offsetWord, index, (recordOffset_word c.table b.valid inside).1]
  have p := record_range c.table b.valid inside
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, p.2.2.1, p.2.1, rfl⟩)))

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

theorem prepared_regs_peers (base : Address) (i : Fin 22) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 22) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 22} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 22} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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

private theorem closedFall {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (b : Boundary c p s) (stable : Stable p s t) (same : t.mem = s.mem)
    (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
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

private theorem at_target (base : Address) (offset : Nat) (even : base.toNat % 2 = 0)
    (offsetEven : offset % 2 = 0) : Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 :=
  aligned_offset base even offset offsetEven

private theorem writeOutput {s : Machine} {address physical value : Address}
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (read : (rX_bits (.Regidx 13#5)).run s = .ok address s) :
    (vmem_write (.Regidx 13#5) 0#64 8 value (.Store .Data) false false false).run s =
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
    (pc : t.regs.get? .PC = some (sitePC c.base 19)) (value : Address)
    (out : t.regs.get? .x13 = some c.output) (register : t.regs.get? .x17 = some value)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) t (([19, 20, 21] : List (Fin 22)).map (expectedEvent c p s)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord t (p.physical c.output) value).mem := by
  let u := stored c.base (p.physical c.output) value t
  let v := writeAdvanced c.base 20 u .x10 0#64
  let f := jumpAdvanced c.base 21 v c.stop
  let m := prepared c.base 19 t
  have stableM := stable.put .nextPC (sequentialTarget c.base 19) rfl
  have step19 : ClosedSingle c p 19 t u := by
    intro writes safe
    obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
    let w := applyPeerWrites t writes
    let before := prepared c.base 19 w
    have stableBefore := stable'.put .nextPC (sequentialTarget c.base 19) rfl
    have readOut : (rX_bits (.Regidx 13)).run before = .ok c.output before := by
      have known : before.regs.get? .x13 = some c.output := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using out
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x13 c.output known]
    have readV : (rX_bits (.Regidx 17)).run before = .ok value before := by
      have known : before.regs.get? .x17 = some value := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using register
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x17 value known]
    have storeEffect := execute_store_value before _ value
      readV (writeOutput (b.write before stableBefore) b.outputAligned readOut)
    have pc' : w.regs.get? .PC = some (sitePC c.base 19) := by
      simpa only [w, applyPeerWrites_regs] using pc
    have each := retire_site (siteAt_mem 19) (sitePC c.base 19) (sequentialTarget c.base 19) pc'
      storeEffect (read_put _ _ _)
    have step := (one b stable' image' pc' each).step
    have apart : ∀ z ∈ writes, ∀ i < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 i :=
      fun z member => (safe z member).2.2.2.1
    simpa only [w, before, u, observe_peers, stored, prepared, put_peers,
      patchWord_commute_peers _ _ _ writes apart] using step
  have stableU := (stable_patch b stableM value).put .PC (sequentialTarget c.base 19) rfl
  have imageU := image_patched (t := m) b loaded value
  have pcU : u.regs.get? .PC = some (sitePC c.base 20) := by
    rw [← next_pc c.base 19 20 (by decide)]
    exact read_put _ _ _
  have step20 : ClosedSingle c p 20 u v := closedWrite b stableU imageU 20 pcU .x10 0 (by decide)
    (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableV := stable_write stableU c.base 20 .x10 0 (by decide)
  have pcV : v.regs.get? .PC = some (sitePC c.base 21) := by
    rw [← next_pc c.base 20 21 (by decide)]
    exact read_put _ _ _
  have step21 : ClosedSingle c p 21 v f := by
    apply closedJump b stableV imageU 21 pcV c.stop
    intro m stablePrepared regs
    have profile := b.profile m stablePrepared
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 21) := by
      rw [regs]
      exact read_put _ _ _
    exact Libp2p.VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 21)
      linkM next b.returnEven ⟨profile.1, profile.2.1⟩
  have edge19 : observe c.base (siteAt 19) t = expectedEvent c p s 19 := by
    change Observation.mk _ _ ((t.regs.get? .x13).map fun q => (q, 8)) = _
    rw [out]
    rfl
  have edge20 : observe c.base (siteAt 20) u = expectedEvent c p s 20 := rfl
  have edge21 : observe c.base (siteAt 21) v = expectedEvent c p s 21 := rfl
  have retire := step19.cons (step20.cons (step21.cons (.done f (read_put _ _ _))))
  rw [edge19, edge20, edge21] at retire
  refine ⟨f, retire, stable_branch stableV c.base 21 c.stop, ?_, ?_⟩
  · simp (disch := decide) only [f, v, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  · exact patchWord_mem_congr m t _ _ rfl





private theorem result_word {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s) :
    (if low32 (c.handle p s) < countWord c.table then
      if isLive (c.header p s) (c.handle p s) then offsetWord c.table (c.handle p s) else 0#64
      else 0#64) = c.result p s :=
  lookup_word c.table b.valid (c.headerAt p s) (c.handle p s)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (argDescriptor : s.regs.get? .x11 = some c.descriptor)
    (argHandle : s.regs.get? .x12 = some c.input)
    (argOutput : s.regs.get? .x13 = some c.output)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c p s).map (expectedEvent c p s)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord s (p.physical c.output) (c.result p s)).mem := by
  let handle := c.handle p s
  let h := c.header p s
  let offset := offsetWord c.table handle
  let count := countWord c.table
  let stride := BitVec.ofNat 64 c.table.kind.stride
  let start := BitVec.ofNat 64 c.table.start
  let t0 := s
  have stable0 := Stable.refl p s
  let t1 := writeAdvanced c.base 0 t0 .x14 handle
  have step0 : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b stable0 rfl loaded 0 pc0 0 (.Regidx 12) (.Regidx 14)
      .x14 (by decide) rfl c.input c.input (sum := by
        change c.input + 0#64 = c.input
        first | rfl | rw [BitVec.add_zero]) (Or.inl rfl) handle rfl
    · intro u regs
      have known : u.regs.get? .x12 = some c.input := by
        rw [regs]
        simp (disch := decide) only [t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x12 _ known] <;> exact run_read u .x12 _ known
    · intro u
      rfl
  have stable1 := stable_write stable0 c.base 0 .x14 handle (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x15 (handle <<< 32)
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedWrite b stable1 loaded 1 pc1 .x15 (handle <<< 32) (by decide)
    intro u regs
    apply execute_slli _ _ _ _ handle
    · have known : u.regs.get? .x14 = some handle := by
        rw [regs]
        simp (disch := decide) only [t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x14 _ known] <;> exact run_read u .x14 _ known
    · rfl
  have stable2 := stable_write stable1 c.base 1 .x15 (handle <<< 32) (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x15 (low32 handle)
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedWrite b stable2 loaded 2 pc2 .x15 (low32 handle) (by decide)
    intro u regs
    rw [← high_shift_low handle]
    apply execute_srli _ _ _ _ (handle <<< 32)
    · have known : u.regs.get? .x15 = some (handle <<< 32) := by
        rw [regs]
        simp (disch := decide) only [t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x15 _ known] <;> exact run_read u .x15 _ known
    · rfl
  have stable3 := stable_write stable2 c.base 2 .x15 (low32 handle) (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x16 count
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedLoad b stable3 rfl loaded 3 pc3 8 (.Regidx 11) (.Regidx 16)
      .x16 (by decide) rfl c.descriptor (c.descriptor + 8) (sum := by
        change c.descriptor + 8#64 = (c.descriptor + 8)
        first | rfl | rw [BitVec.add_zero]) (Or.inr (Or.inr (Or.inl rfl))) count b.descriptor1
    · intro u regs
      have known : u.regs.get? .x11 = some c.descriptor := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;> exact run_read u .x11 _ known
    · intro u
      rfl
  have stable4 := stable_write stable3 c.base 3 .x16 count (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x17 0#64
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 loaded 4 pc4 .x17 0 (by decide)
    intro u regs
    apply execute_addi (value := 0#64)
    · rfl
    · rfl
  have stable5 := stable_write stable4 c.base 4 .x17 0#64 (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  have branch5 (m5 : Machine) (stableM5 : Stable p s m5)
      (regs : m5.regs = (prepared c.base 5 t5).regs) : (executeScalar (siteAt 5).scalar).run m5 =
      .ok (.Retire_Success ()) (if low32 handle < count then m5 else put m5 .nextPC (sitePC c.base 19)) := by
    apply execute_bgeu m5 (sitePC c.base 5) _ _ _ _ _ (sitePC c.base 19)
    · simpa (disch := decide) only [regs, prepared, read_put_other] using pc5
    · have known : m5.regs.get? .x15 = some (low32 handle) := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m5 .x15 _ known] <;> exact run_read m5 .x15 _ known
    · have known : m5.regs.get? .x16 = some count := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
          read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m5 .x16 _ known] <;> exact run_read m5 .x16 _ known
    · change c.base + 14#64 + 50#64 = c.base + 64#64
      rw [BitVec.add_assoc]; rfl
    · exact at_target c.base 64 b.even (by decide)
    · exact (b.profile m5 stableM5).1
  have e0 : observe c.base (siteAt 0) t0 = expectedEvent c p s 0 := by
    change Observation.mk _ _ ((s.regs.get? .x12).map fun q => (q, 8)) = _
    rw [argHandle]
    rfl
  have e3 : observe c.base (siteAt 3) t3 = expectedEvent c p s 3 := by
    change Observation.mk _ _ ((t3.regs.get? .x11).map fun q => (q + 8#64, 8)) = _
    rw [(stable3.1.registers .x11 rfl).trans argDescriptor]
    rfl
  have finish {t : Machine} (st : Stable p s t) (mem : t.mem = s.mem)
      (pc : t.regs.get? .PC = some (sitePC c.base 19))
      (value : Address) (reg : t.regs.get? .x17 = some value)
      (result : value = c.result p s) :
      ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) t (([19, 20, 21] : List (Fin 22)).map (expectedEvent c p s)) f ∧
        Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
        f.mem = (patchWord s (p.physical c.output) (c.result p s)).mem := by
    obtain ⟨f, walk, stable, status, memory⟩ := suffix b st (MemStable.image mem loaded) pc value
      ((st.1.registers .x13 rfl).trans argOutput) reg link
    refine ⟨f, walk, stable, status, ?_⟩
    rw [memory, result]
    exact patchWord_mem_congr t s _ _ mem
  by_cases range : low32 handle < count
  · let t6 := fallthrough c.base 5 t5
    have step5 : ClosedSingle c p 5 t5 t6 := by
      apply closedFall b stable5 loaded 5 pc5
      intro u stableU regs
      simpa only [if_pos range] using branch5 u stableU regs
    have stable6 := stable_fallthrough stable5 c.base 5
    have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
      rw [← next_pc c.base 5 6 (by decide)]
      exact read_put _ _ _
    have offsetEq : low32 handle * stride + start = offset := by
      rw [BitVec.add_comm]
      rfl
    have range' : low32 (c.handle p s) < countWord c.table := range
    let t7 := writeAdvanced c.base 6 t6 .x16 stride
    have step6 : ClosedSingle c p 6 t6 t7 := by
      apply closedLoad b stable6 rfl loaded 6 pc6 16 (.Regidx 11) (.Regidx 16)
        .x16 (by decide) rfl c.descriptor (c.descriptor + 16) (sum := by
          change c.descriptor + 16#64 = (c.descriptor + 16)
          first | rfl | rw [BitVec.add_zero]) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) stride b.descriptor2
      · intro u regs
        have known : u.regs.get? .x11 = some c.descriptor := by
          rw [regs]
          simp (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;> exact run_read u .x11 _ known
      · intro u
        rfl
    have stable7 := stable_write stable6 c.base 6 .x16 stride (by decide)
    have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
      rw [← next_pc c.base 6 7 (by decide)]
      exact read_put _ _ _
    let t8 := writeAdvanced c.base 7 t7 .x15 (low32 handle * stride)
    have step7 : ClosedSingle c p 7 t7 t8 := by
      apply closedWrite b stable7 loaded 7 pc7 .x15 (low32 handle * stride) (by decide)
      intro u regs
      apply execute_multiply (x := (low32 handle)) (y := stride)
      · have known : u.regs.get? .x15 = some (low32 handle) := by
          rw [regs]
          simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x15 _ known] <;> exact run_read u .x15 _ known
      · have known : u.regs.get? .x16 = some stride := by
          rw [regs]
          simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x16 _ known] <;> exact run_read u .x16 _ known
      · rfl
    have stable8 := stable_write stable7 c.base 7 .x15 (low32 handle * stride) (by decide)
    have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
      rw [← next_pc c.base 7 8 (by decide)]
      exact read_put _ _ _
    let t9 := writeAdvanced c.base 8 t8 .x16 start
    have step8 : ClosedSingle c p 8 t8 t9 := by
      apply closedLoad b stable8 rfl loaded 8 pc8 0 (.Regidx 11) (.Regidx 16)
        .x16 (by decide) rfl c.descriptor c.descriptor (sum := by
          change c.descriptor + 0#64 = c.descriptor
          first | rfl | rw [BitVec.add_zero]) (Or.inr (Or.inl rfl)) start b.descriptor0
      · intro u regs
        have known : u.regs.get? .x11 = some c.descriptor := by
          rw [regs]
          simp (disch := decide) only [t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known] <;> exact run_read u .x11 _ known
      · intro u
        rfl
    have stable9 := stable_write stable8 c.base 8 .x16 start (by decide)
    have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
      rw [← next_pc c.base 8 9 (by decide)]
      exact read_put _ _ _
    let t10 := writeAdvanced c.base 9 t9 .x15 offset
    have step9 : ClosedSingle c p 9 t9 t10 := by
      apply closedWrite b stable9 loaded 9 pc9 .x15 offset (by decide)
      intro u regs
      apply execute_add (x := (low32 handle * stride)) (y := start)
      · have known : u.regs.get? .x15 = some (low32 handle * stride) := by
          rw [regs]
          simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x15 _ known] <;> exact run_read u .x15 _ known
      · have known : u.regs.get? .x16 = some start := by
          rw [regs]
          simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x16 _ known] <;> exact run_read u .x16 _ known
      · rw [offsetEq]; rfl
    have stable10 := stable_write stable9 c.base 9 .x15 offset (by decide)
    have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
      rw [← next_pc c.base 9 10 (by decide)]
      exact read_put _ _ _
    let t11 := writeAdvanced c.base 10 t10 .x5 (c.state + offset)
    have step10 : ClosedSingle c p 10 t10 t11 := by
      apply closedWrite b stable10 loaded 10 pc10 .x5 (c.state + offset) (by decide)
      intro u regs
      apply execute_add (x := c.state) (y := offset)
      · have known : u.regs.get? .x10 = some c.state := by
          rw [regs]
          simp (disch := decide) only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known] <;> exact run_read u .x10 _ known
      · have known : u.regs.get? .x15 = some offset := by
          rw [regs]
          simp (disch := decide) only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x15 _ known] <;> exact run_read u .x15 _ known
      · rfl
    have stable11 := stable_write stable10 c.base 10 .x5 (c.state + offset) (by decide)
    have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
      rw [← next_pc c.base 10 11 (by decide)]
      exact read_put _ _ _
    let t12 := writeAdvanced c.base 11 t11 .x16 h
    have step11 : ClosedSingle c p 11 t11 t12 := by
      apply closedLoad b stable11 rfl loaded 11 pc11 0 (.Regidx 5) (.Regidx 16)
        .x16 (by decide) rfl (c.state + offset) (c.state + offset) (sum := by
          change (c.state + offset) + 0#64 = (c.state + offset)
          first | rfl | rw [BitVec.add_zero]) (header_readable b range) h rfl
      · intro u regs
        have known : u.regs.get? .x5 = some (c.state + offset) := by
          rw [regs]
          simp (disch := decide) only [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x5 _ known] <;> exact run_read u .x5 _ known
      · intro u
        rfl
    have stable12 := stable_write stable11 c.base 11 .x16 h (by decide)
    have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by
      rw [← next_pc c.base 11 12 (by decide)]
      exact read_put _ _ _
    let t13 := writeAdvanced c.base 12 t12 .x5 (h <<< 32)
    have step12 : ClosedSingle c p 12 t12 t13 := by
      apply closedWrite b stable12 loaded 12 pc12 .x5 (h <<< 32) (by decide)
      intro u regs
      apply execute_slli _ _ _ _ h
      · have known : u.regs.get? .x16 = some h := by
          rw [regs]
          simp (disch := decide) only [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x16 _ known] <;> exact run_read u .x16 _ known
      · rfl
    have stable13 := stable_write stable12 c.base 12 .x5 (h <<< 32) (by decide)
    have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
      rw [← next_pc c.base 12 13 (by decide)]
      exact read_put _ _ _
    let t14 := writeAdvanced c.base 13 t13 .x5 (low32 h)
    have step13 : ClosedSingle c p 13 t13 t14 := by
      apply closedWrite b stable13 loaded 13 pc13 .x5 (low32 h) (by decide)
      intro u regs
      rw [← high_shift_low h]
      apply execute_srli _ _ _ _ (h <<< 32)
      · have known : u.regs.get? .x5 = some (h <<< 32) := by
          rw [regs]
          simp (disch := decide) only [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x5 _ known] <;> exact run_read u .x5 _ known
      · rfl
    have stable14 := stable_write stable13 c.base 13 .x5 (low32 h) (by decide)
    have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
      rw [← next_pc c.base 13 14 (by decide)]
      exact read_put _ _ _
    let t15 := writeAdvanced c.base 14 t14 .x14 (high32 handle)
    have step14 : ClosedSingle c p 14 t14 t15 := by
      apply closedWrite b stable14 loaded 14 pc14 .x14 (high32 handle) (by decide)
      intro u regs
      apply execute_srli _ _ _ _ handle
      · have known : u.regs.get? .x14 = some handle := by
          rw [regs]
          simp (disch := decide) only [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x14 _ known] <;> exact run_read u .x14 _ known
      · rfl
    have stable15 := stable_write stable14 c.base 14 .x14 (high32 handle) (by decide)
    have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
      rw [← next_pc c.base 14 15 (by decide)]
      exact read_put _ _ _
    have branch15 (m15 : Machine) (stableM15 : Stable p s m15)
        (regs : m15.regs = (prepared c.base 15 t15).regs) : (executeScalar (siteAt 15).scalar).run m15 =
        .ok (.Retire_Success ()) (if low32 h = high32 handle then m15 else put m15 .nextPC (sitePC c.base 19)) := by
      apply execute_bne m15 (sitePC c.base 15) _ _ _ _ _ (sitePC c.base 19)
      · simpa (disch := decide) only [regs, prepared, read_put_other] using pc15
      · have known : m15.regs.get? .x5 = some (low32 h) := by
          rw [regs]
          simp (disch := decide) only [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m15 .x5 _ known] <;> exact run_read m15 .x5 _ known
      · have known : m15.regs.get? .x14 = some (high32 handle) := by
          rw [regs]
          simp (disch := decide) only [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
            read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m15 .x14 _ known] <;> exact run_read m15 .x14 _ known
      · change c.base + 50#64 + 14#64 = c.base + 64#64
        rw [BitVec.add_assoc]; rfl
      · exact at_target c.base 64 b.even (by decide)
      · exact (b.profile m15 stableM15).1
    have e6 : observe c.base (siteAt 6) t6 = expectedEvent c p s 6 := by
      change Observation.mk _ _ ((t6.regs.get? .x11).map fun q => (q + 16#64, 8)) = _
      have addr : t6.regs.get? .x11 = some c.descriptor :=
        (stable6.1.registers .x11 rfl).trans argDescriptor
      rw [addr]
      rfl
    have e8 : observe c.base (siteAt 8) t8 = expectedEvent c p s 8 := by
      change Observation.mk _ _ ((t8.regs.get? .x11).map fun q => (q, 8)) = _
      have addr : t8.regs.get? .x11 = some c.descriptor :=
        (stable8.1.registers .x11 rfl).trans argDescriptor
      rw [addr]
      rfl
    have e11 : observe c.base (siteAt 11) t11 = expectedEvent c p s 11 := by
      change Observation.mk _ _ ((t11.regs.get? .x5).map fun q => (q, 8)) = _
      rw [show t11.regs.get? .x5 = some (c.state + offset) from by
        simp (disch := decide) only [t11, writeAdvanced, finishAt, read_put_other, read_put]]
      rfl
    have prefixRun {u f : Machine} {trace : List Observation} (step15 : ClosedSingle c p 15 t15 u)
        (rest : ClosedExecution c.base c.stop (PeerSafe c p) u trace f) :
        ClosedExecution c.base c.stop (PeerSafe c p) s (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 22)).map
          (expectedEvent c p s) ++ trace) f := by
      have walk := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons
        (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons
        (step12.cons (step13.cons (step14.cons (step15.cons rest)))))))))))))))
      rw [e0, e3, e6, e8, e11] at walk
      exact walk
    by_cases generation : low32 h = high32 handle
    · let t16 := fallthrough c.base 15 t15
      have step15 : ClosedSingle c p 15 t15 t16 := by
        apply closedFall b stable15 loaded 15 pc15
        intro u stableU regs
        simpa only [if_pos generation] using branch15 u stableU regs
      have stable16 := stable_fallthrough stable15 c.base 15
      have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
        rw [← next_pc c.base 15 16 (by decide)]
        exact read_put _ _ _
      have generation' : low32 (c.header p s) = high32 (c.handle p s) := generation
      let t17 := writeAdvanced c.base 16 t16 .x16 (high32 h)
      have step16 : ClosedSingle c p 16 t16 t17 := by
        apply closedWrite b stable16 loaded 16 pc16 .x16 (high32 h) (by decide)
        intro u regs
        apply execute_srli _ _ _ _ h
        · have known : u.regs.get? .x16 = some h := by
            rw [regs]
            simp (disch := decide) only [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
              read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x16 _ known] <;> exact run_read u .x16 _ known
        · rfl
      have stable17 := stable_write stable16 c.base 16 .x16 (high32 h) (by decide)
      have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by
        rw [← next_pc c.base 16 17 (by decide)]
        exact read_put _ _ _
      have branch17 (m17 : Machine) (stableM17 : Stable p s m17)
          (regs : m17.regs = (prepared c.base 17 t17).regs) : (executeScalar (siteAt 17).scalar).run m17 =
          .ok (.Retire_Success ()) (if high32 h = 0#64 then put m17 .nextPC (sitePC c.base 19) else m17) := by
        apply execute_beqz m17 (sitePC c.base 17) _ _ _ (sitePC c.base 19)
        · simpa (disch := decide) only [regs, prepared, read_put_other] using pc17
        · have known : m17.regs.get? .x16 = some (high32 h) := by
            rw [regs]
            simp (disch := decide) only [t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
              read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m17 .x16 _ known] <;> exact run_read m17 .x16 _ known
        · change c.base + 58#64 + 6#64 = c.base + 64#64
          rw [BitVec.add_assoc]; rfl
        · exact at_target c.base 64 b.even (by decide)
        · exact (b.profile m17 stableM17).1
      by_cases live : high32 h = 0#64
      · let t19 := jumpAdvanced c.base 17 t17 (sitePC c.base 19)
        have step17 : ClosedSingle c p 17 t17 t19 := by
          apply closedJump b stable17 loaded 17 pc17 (sitePC c.base 19)
          intro u stableU regs
          simpa only [if_pos live] using branch17 u stableU regs
        have st := stable_branch stable17 c.base 17 (sitePC c.base 19)
        have reg : t19.regs.get? .x17 = some 0#64 := by
          simp (disch := decide) only [t19, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5,
            jumpAdvanced, prepared, writeAdvanced, finishAt, fallthrough, read_put_other, read_put]
        have live' : high32 (c.header p s) = 0 := live
        have result : (0#64) = c.result p s := by
          have eq := result_word b
          simpa only [if_pos range', if_neg (fun h : isLive (c.header p s) (c.handle p s) => h.2 live')] using eq
        obtain ⟨f, tail, stable, status, mem⟩ := finish st rfl (read_put _ _ _) 0 reg result
        refine ⟨f, ?_, stable, status, mem⟩
        have run := prefixRun step15 (step16.cons (step17.cons tail))
        simpa only [path, if_pos range', if_pos generation', if_pos live', List.append_nil] using run
      · let t18 := fallthrough c.base 17 t17
        have step17 : ClosedSingle c p 17 t17 t18 := by
          apply closedFall b stable17 loaded 17 pc17
          intro u stableU regs
          simpa only [if_neg live] using branch17 u stableU regs
        have stable18 := stable_fallthrough stable17 c.base 17
        have pc18 : t18.regs.get? .PC = some (sitePC c.base 18) := by
          rw [← next_pc c.base 17 18 (by decide)]
          exact read_put _ _ _
        let t19 := writeAdvanced c.base 18 t18 .x17 offset
        have step18 : ClosedSingle c p 18 t18 t19 := by
          apply closedWrite b stable18 loaded 18 pc18 .x17 offset (by decide)
          intro u regs
          apply execute_add (x := 0#64) (y := offset)
          · rfl
          · have known : u.regs.get? .x15 = some offset := by
              rw [regs]
              simp (disch := decide) only [t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, fallthrough,
                read_put_other, read_put, argState, argDescriptor, argHandle, argOutput]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x15 _ known] <;> exact run_read u .x15 _ known
          · rw [BitVec.zero_add]; rfl
        have stable19 := stable_write stable18 c.base 18 .x17 offset (by decide)
        have pc19 : t19.regs.get? .PC = some (sitePC c.base 19) := by
          rw [← next_pc c.base 18 19 (by decide)]
          exact read_put _ _ _
        have reg : t19.regs.get? .x17 = some offset := by
          simp (disch := decide) only [t19, writeAdvanced, finishAt, read_put_other, read_put]
        have live' : ¬high32 (c.header p s) = 0 := live
        have result : offset = c.result p s := by
          have eq := result_word b
          simpa only [if_pos range', if_pos (show isLive (c.header p s) (c.handle p s) from ⟨generation', live'⟩)] using eq
        obtain ⟨f, tail, stable, status, mem⟩ := finish stable19 rfl pc19 offset reg result
        refine ⟨f, ?_, stable, status, mem⟩
        have run := prefixRun step15 (step16.cons (step17.cons (step18.cons tail)))
        simpa only [path, if_pos range', if_pos generation', if_neg live'] using run
    · let t19 := jumpAdvanced c.base 15 t15 (sitePC c.base 19)
      have step15 : ClosedSingle c p 15 t15 t19 := by
        apply closedJump b stable15 loaded 15 pc15 (sitePC c.base 19)
        intro u stableU regs
        simpa only [if_neg generation] using branch15 u stableU regs
      have st := stable_branch stable15 c.base 15 (sitePC c.base 19)
      have reg : t19.regs.get? .x17 = some 0#64 := by
        simp (disch := decide) only [t19, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5,
          jumpAdvanced, prepared, writeAdvanced, finishAt, fallthrough, read_put_other, read_put]
      have generation' : ¬low32 (c.header p s) = high32 (c.handle p s) := generation
      have result : (0#64) = c.result p s := by
        have eq := result_word b
        simpa only [if_pos range', if_neg (fun live : isLive (c.header p s) (c.handle p s) => generation' live.1)] using eq
      obtain ⟨f, tail, stable, status, mem⟩ := finish st rfl (read_put _ _ _) 0 reg result
      refine ⟨f, ?_, stable, status, mem⟩
      have run := prefixRun step15 tail
      simpa only [path, if_pos range', if_neg generation', List.append_nil] using run
  · let t19 := jumpAdvanced c.base 5 t5 (sitePC c.base 19)
    have step5 : ClosedSingle c p 5 t5 t19 := by
      apply closedJump b stable5 loaded 5 pc5 (sitePC c.base 19)
      intro u stableU regs
      simpa only [if_neg range] using branch5 u stableU regs
    have st := stable_branch stable5 c.base 5 (sitePC c.base 19)
    have reg : t19.regs.get? .x17 = some 0#64 := by
      simp (disch := decide) only [t19, t5, jumpAdvanced, prepared, writeAdvanced,
        finishAt, read_put_other, read_put]
    have range' : ¬(low32 (c.handle p s) < countWord c.table) := range
    have result : (0#64) = c.result p s := by
      have eq := result_word b
      simpa only [if_neg range'] using eq
    obtain ⟨f, tail, stable, status, mem⟩ := finish st rfl (read_put _ _ _) 0 reg result
    have run := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons tail)))))
    rw [e0, e3] at run
    refine ⟨f, ?_, stable, status, mem⟩
    simpa only [path, if_neg range', List.append_nil] using run

end Libp2p.Slot.RISCV64
