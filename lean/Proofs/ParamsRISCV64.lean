import Proofs.ShellRoomRISCV64Steps
import Proofs.ParamsRISCV64Boundary
import Proofs.ParamsRISCV64Steps
import Proofs.ParamsRISCV64Interleavings

namespace Libp2p.Params.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_addi execute_andi)
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 20)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 20) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 20}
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
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
  have topicAligned : c.topic.toNat % 8 = 0 := by
    rw [b.topicOffset, show c.start p s + c.index p s * 456 = BitVec.ofNat 64
      (TopicAt.slotOffset (c.start p s).toNat (c.index p s).toNat) from TopicAt.scalarOffset _ _,
      BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    exact TopicAt.aligned b.layout _
  rcases readable with rfl | rfl | rfl | rfl | rfl
  · exact b.inputAligned
  · exact aligned_sum _ _ b.stateAligned rfl
  · exact aligned_sum _ _ b.stateAligned topicAligned
  · exact aligned_sum _ _ (aligned_sum _ _ b.stateAligned topicAligned) rfl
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

theorem prepared_regs_peers (base : Address) (i : Fin 20) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 20) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 20} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 20} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (pc : t.regs.get? .PC = some (sitePC c.base 17)) (value : Address)
    (out : t.regs.get? .x12 = some c.output) (register : t.regs.get? .x11 = some value)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) t (([17, 18, 19] : List (Fin 20)).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.regs.get? .x14 = t.regs.get? .x14 ∧
      f.mem = (patchWord t (p.physical c.output) value).mem := by
  let u := stored c.base (p.physical c.output) value t
  let v := writeAdvanced c.base 18 u .x10 0#64
  let f := jumpAdvanced c.base 19 v c.stop
  let m := prepared c.base 17 t
  have stableM := stable.put .nextPC (sequentialTarget c.base 17) rfl
  have step7 : ClosedSingle c p 17 t u := by
    intro writes safe
    obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
    let w := applyPeerWrites t writes
    let before := prepared c.base 17 w
    have stableBefore := stable'.put .nextPC (sequentialTarget c.base 17) rfl
    have readOut : (rX_bits (.Regidx 12)).run before = .ok c.output before := by
      have known : before.regs.get? .x12 = some c.output := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using out
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x12 c.output known]
    have readV : (rX_bits (.Regidx 11)).run before = .ok value before := by
      have known : before.regs.get? .x11 = some value := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using register
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x11 value known]
    have storeEffect := execute_store_value before _ value
      readV (writeOutput (b.write before stableBefore) b.outputAligned readOut)
    have pc' : w.regs.get? .PC = some (sitePC c.base 17) := by
      simpa only [w, applyPeerWrites_regs] using pc
    have each := retire_site (siteAt_mem 17) (sitePC c.base 17) (sequentialTarget c.base 17) pc'
      storeEffect (read_put _ _ _)
    have step := (one b stable' image' pc' each).step
    have apart : ∀ z ∈ writes, ∀ i < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 i :=
      fun z member => (safe z member).2.2.2.1
    simpa only [w, before, u, observe_peers, stored, prepared, put_peers,
      patchWord_commute_peers _ _ _ writes apart] using step
  have stableU := (stable_patch b stableM value).put .PC (sequentialTarget c.base 17) rfl
  have imageU := image_patched (t := m) b loaded value
  have pcU : u.regs.get? .PC = some (sitePC c.base 18) := by
    rw [← next_pc c.base 17 18 (by decide)]
    exact read_put _ _ _
  have step8 : ClosedSingle c p 18 u v := closedWrite b stableU imageU 18 pcU .x10 0 (by decide)
    (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableV := stable_write stableU c.base 18 .x10 0 (by decide)
  have pcV : v.regs.get? .PC = some (sitePC c.base 19) := by
    rw [← next_pc c.base 18 19 (by decide)]
    exact read_put _ _ _
  have step9 : ClosedSingle c p 19 v f := by
    apply closedJump b stableV imageU 19 pcV c.stop
    intro m stablePrepared regs
    have profile := b.profile m stablePrepared
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 19) := by
      rw [regs]
      exact read_put _ _ _
    exact Libp2p.VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 19)
      linkM next b.returnEven ⟨profile.1, profile.2.1⟩
  have edge7 : observe c.base (siteAt 17) t = expectedEvent c 17 := by
    change Observation.mk _ _ ((t.regs.get? .x12).map fun q => (q, 8)) = _
    rw [out]
    rfl
  have edge8 : observe c.base (siteAt 18) u = expectedEvent c 18 := rfl
  have edge9 : observe c.base (siteAt 19) v = expectedEvent c 19 := rfl
  have retire := step7.cons (step8.cons (step9.cons (.done f (read_put _ _ _))))
  rw [edge7, edge8, edge9] at retire
  refine ⟨f, retire, stable_branch stableV c.base 19 c.stop, ?_, ?_, ?_⟩
  · simp (disch := decide) only [f, v, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  · simp (disch := decide) only [f, v, u, jumpAdvanced, writeAdvanced, finishAt, prepared,
      stored, read_put_other]
    change (prepared c.base 17 t).regs.get? .x14 = _
    exact read_put_other _ _ _ _ (by decide)
  · exact patchWord_mem_congr m t _ _ rfl





private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem execute_shift_one (s after : Machine) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value >>> (1 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 1 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        (value >>> (1 : Nat)) := rfl
  erw [bits, write]
  rfl

private theorem nz (v : Address) : ShellRoom.RISCV64.borrow 0 v = (if v = 0#64 then 0 else 1) := by
  unfold ShellRoom.RISCV64.borrow
  have eq : (0#64 < v) ↔ v ≠ 0#64 := by
    rw [BitVec.lt_def]
    simp only [BitVec.toNat_zero]
    constructor
    · intro gt z
      simp [z] at gt
    · intro ne
      apply Nat.pos_of_ne_zero
      intro z
      exact ne (BitVec.eq_of_toNat_eq z)
  by_cases z : v = 0#64 <;> simp [eq, z]

set_option linter.unusedSimpArgs false in
private theorem mask_bit (f : Address) : (f &&& 2#64) >>> (1 : Nat) =
    (if f &&& 2#64 = 0#64 then 0 else 1) := by
  have bits : f &&& 2#64 = if f.getLsbD 1 then 2#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and]
    by_cases h : i = 1
    · subst i
      cases hf : f.getLsbD 1
      · simp only [hf, Bool.false_and, ite_false]
        rfl
      · simp only [hf, Bool.true_and, ite_true]
    · have hp : (2#64).getLsbD i = false := by
        change Nat.testBit (2^1) i = false
        exact Nat.testBit_two_pow_of_ne (Ne.symm h)
      simp only [hp, Bool.and_false]
      cases f.getLsbD 1
      · simp
      · exact hp.symm
  rw [bits]
  cases f.getLsbD 1 <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement_with_temp {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (argIndex : s.regs.get? .x11 = some c.input)
    (argOutput : s.regs.get? .x12 = some c.output)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s (path.map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      (∃ v, f.regs.get? .x14 = some v) ∧
      f.mem = (patchWord s (p.physical c.output) (c.result p s)).mem := by
  let idx := c.index p s
  let start := c.start p s
  let stride : Address := 456
  let product := idx * stride
  let offset := product + start
  let record := c.usedAddress
  let uField := c.used p s
  let fField := c.flags p s
  let sField := c.scoring p s
  let usedBit := ShellRoom.RISCV64.borrow 0 uField
  let flagMasked := fField &&& 2#64
  let flagBit := flagMasked >>> (1 : Nat)
  let enabledBit := ShellRoom.RISCV64.borrow 0 sField
  let partialBit := usedBit &&& flagBit
  let permit := partialBit &&& enabledBit
  let value := (offset + 320#64) * permit
  have positioned : offset = c.topic := by
    rw [b.topicOffset]
    exact BitVec.add_comm _ _
  have correct : value = c.result p s := by
    have plus : offset + 320#64 = start + idx * 456 + 320 := by
      change (idx * 456#64 + start) + 320#64 = _
      rw [BitVec.add_comm (idx * 456#64) start]
      rfl
    change (offset + 320#64) * ((ShellRoom.RISCV64.borrow 0 uField &&&
      ((fField &&& 2#64) >>> (1 : Nat))) &&& ShellRoom.RISCV64.borrow 0 sField) = _
    rw [nz, nz, mask_bit, plus, scalarParams]
    unfold Call.result Libp2p.Params.result
    change _ = if active uField fField sField then _ else _
    by_cases hu : uField = 0#64 <;> by_cases hf : fField &&& 2#64 = 0#64 <;>
      by_cases hs : sField = 0#64 <;> simp [active, hu, hf, hs, idx, start]
  have stable0 := Stable.refl p s
  let t1 := writeAdvanced c.base 0 s .x11 idx
  have step0 : ClosedSingle c p 0 s t1 := by
    apply closedLoad b stable0 rfl loaded 0 pc0 0 (.Regidx 11) (.Regidx 11)
      .x11 (by decide) rfl c.input c.input (by change c.input + 0#64 = _; simp) (.inl rfl) idx rfl
    · intro m regs
      have known : m.regs.get? .x11 = some c.input := by
        rw [regs]
        simp (disch := decide) only [prepared, writeAdvanced, finishAt, read_put_other, read_put]
        exact argIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m
      rfl
  have stable1 := stable_write stable0 c.base 0 .x11 idx (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x13 start
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedLoad b stable1 rfl loaded 1 pc1 1344 (.Regidx 10) (.Regidx 13)
      .x13 (by decide) rfl c.state c.tableField rfl (.inr (.inl rfl)) start rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simp (disch := decide) only [t1, prepared, writeAdvanced, finishAt, read_put_other, read_put]
        exact argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m
      rfl
  have stable2 := stable_write stable1 c.base 1 .x13 start (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x14 stride
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedWrite b stable2 loaded 2 pc2 .x14 stride (by decide)
    intro m _
    exact execute_addi m _ (.Regidx 0) (.Regidx 14) 456 0 rfl rfl
  have stable3 := stable_write stable2 c.base 2 .x14 stride (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x11 product
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 loaded 3 pc3 .x11 product (by decide)
    intro m regs
    apply execute_multiply (x := idx) (y := stride)
    · have known : m.regs.get? .x11 = some idx := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · have known : m.regs.get? .x14 = some stride := by
        rw [regs]
        simp (disch := decide) only [t3, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable4 := stable_write stable3 c.base 3 .x11 product (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x11 offset
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 loaded 4 pc4 .x11 offset (by decide)
    intro m regs
    apply execute_add (x := product) (y := start)
    · have known : m.regs.get? .x11 = some product := by
        rw [regs]
        simp (disch := decide) only [t4, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · have known : m.regs.get? .x13 = some start := by
        rw [regs]
        simp (disch := decide) only [t4, t3, t2, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · rfl
  have stable5 := stable_write stable4 c.base 4 .x11 offset (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x14 record
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b stable5 loaded 5 pc5 .x14 record (by decide)
    intro m regs
    apply execute_add (x := c.state) (y := offset)
    · have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, prepared, writeAdvanced, finishAt, read_put_other, read_put]
        exact argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · have known : m.regs.get? .x11 = some offset := by
        rw [regs]
        simp (disch := decide) only [t5, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · change (wX_bits (.Regidx 14) (c.state + offset)).run m = _
      rw [positioned]
      rfl
  have stable6 := stable_write stable5 c.base 5 .x14 record (by decide)
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x13 uField
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedLoad b stable6 rfl loaded 6 pc6 0 (.Regidx 14) (.Regidx 13)
      .x13 (by decide) rfl record c.usedAddress (by change record + 0#64 = _; rw [BitVec.add_zero]) (.inr (.inr (.inl rfl))) uField rfl
    · intro m regs
      have known : m.regs.get? .x14 = some record := by
        rw [regs]
        simp (disch := decide) only [t6, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · intro m
      rfl
  have stable7 := stable_write stable6 c.base 6 .x13 uField (by decide)
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced c.base 7 t7 .x13 usedBit
  have step7 : ClosedSingle c p 7 t7 t8 := by
    apply closedWrite b stable7 loaded 7 pc7 .x13 usedBit (by decide)
    intro m regs
    apply ShellRoom.RISCV64.execute_sltu m _ (.Regidx 0) (.Regidx 13) (.Regidx 13) 0 uField
    · rfl
    · have known : m.regs.get? .x13 = some uField := by
        rw [regs]
        simp (disch := decide) only [t7, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · rfl
  have stable8 := stable_write stable7 c.base 7 .x13 usedBit (by decide)
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced c.base 8 t8 .x14 fField
  have step8 : ClosedSingle c p 8 t8 t9 := by
    apply closedLoad b stable8 rfl loaded 8 pc8 8 (.Regidx 14) (.Regidx 14)
      .x14 (by decide) rfl record c.flagsAddress rfl (.inr (.inr (.inr (.inl rfl)))) fField rfl
    · intro m regs
      have known : m.regs.get? .x14 = some record := by
        rw [regs]
        simp (disch := decide) only [t8, t7, t6, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · intro m
      rfl
  have stable9 := stable_write stable8 c.base 8 .x14 fField (by decide)
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced c.base 9 t9 .x14 flagMasked
  have step9 : ClosedSingle c p 9 t9 t10 := by
    apply closedWrite b stable9 loaded 9 pc9 .x14 flagMasked (by decide)
    intro m regs
    apply execute_andi m _ (.Regidx 14) (.Regidx 14) 2 fField
    · have known : m.regs.get? .x14 = some fField := by
        rw [regs]
        simp (disch := decide) only [t9, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable10 := stable_write stable9 c.base 9 .x14 flagMasked (by decide)
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced c.base 10 t10 .x14 flagBit
  have step10 : ClosedSingle c p 10 t10 t11 := by
    apply closedWrite b stable10 loaded 10 pc10 .x14 flagBit (by decide)
    intro m regs
    apply execute_shift_one m _ (.Regidx 14) (.Regidx 14) flagMasked
    · have known : m.regs.get? .x14 = some flagMasked := by
        rw [regs]
        simp (disch := decide) only [t10, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable11 := stable_write stable10 c.base 10 .x14 flagBit (by decide)
  have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
    rw [← next_pc c.base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced c.base 11 t11 .x13 partialBit
  have step11 : ClosedSingle c p 11 t11 t12 := by
    apply closedWrite b stable11 loaded 11 pc11 .x13 partialBit (by decide)
    intro m regs
    apply ShellRoom.RISCV64.execute_and m _ (.Regidx 13) (.Regidx 14) (.Regidx 13) usedBit flagBit
    · have known : m.regs.get? .x13 = some usedBit := by
        rw [regs]
        simp (disch := decide) only [t11, t10, t9, t8, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · have known : m.regs.get? .x14 = some flagBit := by
        rw [regs]
        simp (disch := decide) only [t11, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable12 := stable_write stable11 c.base 11 .x13 partialBit (by decide)
  have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by
    rw [← next_pc c.base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced c.base 12 t12 .x14 sField
  have step12 : ClosedSingle c p 12 t12 t13 := by
    apply closedLoad b stable12 rfl loaded 12 pc12 920 (.Regidx 10) (.Regidx 14)
      .x14 (by decide) rfl c.state c.scoringAddress rfl (.inr (.inr (.inr (.inr rfl)))) sField rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simp (disch := decide) only [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, prepared, writeAdvanced, finishAt, read_put_other, read_put]
        exact argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m
      rfl
  have stable13 := stable_write stable12 c.base 12 .x14 sField (by decide)
  have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
    rw [← next_pc c.base 12 13 (by decide)]
    exact read_put _ _ _
  let t14 := writeAdvanced c.base 13 t13 .x14 enabledBit
  have step13 : ClosedSingle c p 13 t13 t14 := by
    apply closedWrite b stable13 loaded 13 pc13 .x14 enabledBit (by decide)
    intro m regs
    apply ShellRoom.RISCV64.execute_sltu m _ (.Regidx 0) (.Regidx 14) (.Regidx 14) 0 sField
    · rfl
    · have known : m.regs.get? .x14 = some sField := by
        rw [regs]
        simp (disch := decide) only [t13, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable14 := stable_write stable13 c.base 13 .x14 enabledBit (by decide)
  have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
    rw [← next_pc c.base 13 14 (by decide)]
    exact read_put _ _ _
  let t15 := writeAdvanced c.base 14 t14 .x13 permit
  have step14 : ClosedSingle c p 14 t14 t15 := by
    apply closedWrite b stable14 loaded 14 pc14 .x13 permit (by decide)
    intro m regs
    apply ShellRoom.RISCV64.execute_and m _ (.Regidx 13) (.Regidx 14) (.Regidx 13) partialBit enabledBit
    · have known : m.regs.get? .x13 = some partialBit := by
        rw [regs]
        simp (disch := decide) only [t14, t13, t12, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · have known : m.regs.get? .x14 = some enabledBit := by
        rw [regs]
        simp (disch := decide) only [t14, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
        exact run_read m .x14 _ known
    · rfl
  have stable15 := stable_write stable14 c.base 14 .x13 permit (by decide)
  have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
    rw [← next_pc c.base 14 15 (by decide)]
    exact read_put _ _ _
  let t16 := writeAdvanced c.base 15 t15 .x11 (offset + 320#64)
  have step15 : ClosedSingle c p 15 t15 t16 := by
    apply closedWrite b stable15 loaded 15 pc15 .x11 (offset + 320#64) (by decide)
    intro m regs
    apply execute_addi m _ (.Regidx 11) (.Regidx 11) 320 offset
    · have known : m.regs.get? .x11 = some offset := by
        rw [regs]
        simp (disch := decide) only [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable16 := stable_write stable15 c.base 15 .x11 (offset + 320#64) (by decide)
  have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
    rw [← next_pc c.base 15 16 (by decide)]
    exact read_put _ _ _
  let t17 := writeAdvanced c.base 16 t16 .x11 value
  have step16 : ClosedSingle c p 16 t16 t17 := by
    apply closedWrite b stable16 loaded 16 pc16 .x11 value (by decide)
    intro m regs
    apply execute_multiply (x := (offset + 320#64)) (y := permit)
    · have known : m.regs.get? .x11 = some (offset + 320#64) := by
        rw [regs]
        simp (disch := decide) only [t16, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · have known : m.regs.get? .x13 = some permit := by
        rw [regs]
        simp (disch := decide) only [t16, t15, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · rfl
  have stable17 := stable_write stable16 c.base 16 .x11 value (by decide)
  have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by
    rw [← next_pc c.base 16 17 (by decide)]
    exact read_put _ _ _
  have output : t17.regs.get? .x12 = some c.output := (stable17.1.registers .x12 rfl).trans argOutput
  have computed : t17.regs.get? .x11 = some value := by
    simp (disch := decide) only [t17, writeAdvanced, finishAt, read_put_other, read_put]
  obtain ⟨f, tail, kept, zero, temporary, memory⟩ := suffix b stable17 loaded pc17 value output computed link
  have e0 : observe c.base (siteAt 0) s = expectedEvent c 0 := by
    change Observation.mk _ _ ((s.regs.get? .x11).map fun a => (a, 8)) = _
    rw [argIndex]
    rfl
  have e1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map fun a => (a + 1344#64, 8)) = _
    have state : t1.regs.get? .x10 = some c.state := by
      simpa (disch := decide) only [t1, writeAdvanced, prepared, finishAt, read_put_other] using argState
    rw [state]
    rfl
  have e6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := by
    change Observation.mk _ _ ((t6.regs.get? .x14).map fun a => (a, 8)) = _
    have known : t6.regs.get? .x14 = some record := by
      simp (disch := decide) only [t6, writeAdvanced, finishAt, read_put_other, read_put]
    rw [known]
    rfl
  have e8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := by
    change Observation.mk _ _ ((t8.regs.get? .x14).map fun a => (a + 8#64, 8)) = _
    have known : t8.regs.get? .x14 = some record := by
      simp (disch := decide) only [t8, t7, t6, writeAdvanced, prepared, finishAt, read_put_other, read_put]
    rw [known]
    rfl
  have e12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := by
    change Observation.mk _ _ ((t12.regs.get? .x10).map fun a => (a + 920#64, 8)) = _
    have state : t12.regs.get? .x10 = some c.state := by
      simpa (disch := decide) only [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1,
        writeAdvanced, prepared, finishAt, read_put_other] using argState
    rw [state]
    rfl
  have run := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (tail)))))))))))))))))
  rw [e0, e1, e6, e8, e12] at run
  refine ⟨f, run, kept, zero, ⟨enabledBit,?_⟩, ?_⟩
  · rw [temporary]
    simp (disch := decide) only [t17,t16,t15,t14,writeAdvanced,finishAt,prepared,read_put_other,read_put]
  rw [memory, correct]
  exact patchWord_mem_congr t17 s _ _ rfl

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
  obtain ⟨f, run, kept, zero, _, memory⟩ :=
    closed_refinement_with_temp b loaded pc0 argState argIndex argOutput link
  exact ⟨f, run, kept, zero, memory⟩

end Libp2p.Params.RISCV64
