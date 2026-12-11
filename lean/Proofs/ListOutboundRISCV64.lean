import Proofs.ListOutboundRISCV64Boundary
import Proofs.ListOutboundRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.ListOutboundRISCV64Interleavings

namespace Libp2p.ListOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_addi execute_andi)
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 14)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 14) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 14}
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
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (b : Boundary c p s) {address : Address} (readable : Readable c p s address 8) :
    address.toNat % 8 = 0 := by
  rcases readable with ⟨rfl, _⟩ | ⟨_, impossible⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact b.inputAligned
  · omega
  · exact aligned_sum _ _ b.stateAligned rfl
  · have table : (c.start p s).toNat % 8 = 0 := b.layout.table.offsetAligned
    have product : (c.peer p s * 184#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.mul_mod]
      simp
    exact aligned_sum _ _ (aligned_sum _ _ (aligned_sum _ _ b.stateAligned table) product) rfl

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

theorem prepared_regs_peers (base : Address) (i : Fin 14) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (s : Machine) (i : Fin 14) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p s w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {s : Machine} {i : Fin 14} {t u f : Machine} {events : List Observation}
    (one : ClosedSingle c p s i t u) (rest : ClosedExecution c.base c.stop (PeerSafe c p s) u events f) :
    ClosedExecution c.base c.stop (PeerSafe c p s) t (observe c.base (siteAt i) t :: events) f :=
  .next one rest

private theorem peerContext {c : Call} {p : Placement} {s t : Machine}
    (stable : Stable p s t) (imageHere : ImageMapped (p.view t) c.base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe c p s w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) c.base := by
  refine ⟨stable.trans (stable_peers p t writes (fun w m => (safe w m).1)), ?_⟩
  exact image_peers p t c.base writes imageHere (fun w m i hi => (safe w m).2.1 i (by
    have extent : image.length ≤ executableExtent := by decide +kernel
    omega))

private theorem Single.step {c : Call} {i : Fin 14} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ m : Machine, m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r v)) :
    ClosedSingle c p s i t (writeAdvanced c.base i t r v) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let u := applyPeerWrites t writes
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have step := writeStep b stable' image' i pc' r v neq
    (handler (prepared c.base i u) (prepared_regs_peers c.base i t writes))
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

private theorem closedJump {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
    (handler : ∀ m : Machine, Stable p s m → m.regs = (prepared c.base i t).regs →
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m .nextPC target)) :
    ClosedSingle c p s i t (jumpAdvanced c.base i t target) := by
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
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (disp : BitVec 12) (src dst : regidx) (r : Register) (different : .nextPC ≠ r)
    (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (sum : pointer + sign_extend (m := 64) disp = address)
    (grant : Readable c p s address 8) (value : Address) (data : word p s address = value)
    (rValue : RegisterType r)
    (readReg : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m r rValue)) :
    ClosedSingle c p s i t (writeAdvanced c.base i t r rValue) := by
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
    fun w member => (safe w member).2.2.1 address 8 grant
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

private theorem closedListLoad {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (same : t.mem = s.mem)
    (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 3))
    (atCell : t.regs.get? .x10 = some (c.listCell p s)) :
    ClosedSingle c p s 3 t (writeAdvanced c.base 3 t .x10 (c.peer p s)) := by
  intro writes safe
  obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
  let i : Fin 14 := 3
  let address := c.listCell p s
  have grant : Readable c p s address 4 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let u := applyPeerWrites t writes
  let m := prepared c.base i u
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have stableM := stable'.put .nextPC (sequentialTarget c.base i) rfl
  have physical := (b.read m stableM address 4 grant).ordinary
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := b.dataProfile m stableM
  have aligned : address.toNat % 4 = 0 := by
    unfold address Call.listCell
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),
      Nat.add_mod, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.mul_mod]
    have base : c.list.toNat % 4 = 0 := by
      have h := b.listAligned
      omega
    simp [base]
  have known : m.regs.get? .x10 = some address := by
    simpa (disch := decide) only [m, u, prepared, read_put_other, applyPeerWrites_regs] using atCell
  have access := Libp2p.ShellPollSet.RISCV64.socket_vmem_from_RAM status mode atStatus mp user trans
    physical aligned known (show address + 0#64 = address from BitVec.add_zero _)
    (b.readUnmasked m stableM address 4 grant)
  have apart : ∀ w ∈ writes, ∀ j < 4, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w member => (safe w member).2.2.1 address 4 grant
  have cell : mappedBytes (p.view m) address 4 = mappedBytes (p.view s) address 4 := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address 4 = _
    rw [mappedBytes_peers p t _ 4 writes apart, MemStable.view same]
  rw [cell] at access
  have semantics : (executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m .x10 (c.peer p s)) :=
    execute_load32 m (.Regidx 10) (.Regidx 10) _ _ rfl access
  have step := writeStep b stable' image' i pc' .x10 (c.peer p s) (by decide) semantics
  simpa only [u, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using step.step

set_option linter.unusedSimpArgs false in
private theorem suffix {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 11)) (value : Address)
    (out : t.regs.get? .x13 = some c.output) (register : t.regs.get? .x10 = some value)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p s) t (([11, 12, 13] : List (Fin 14)).map (expectedEvent c p s)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord t (p.physical c.output) value).mem := by
  let u := stored c.base (p.physical c.output) value t
  let v := writeAdvanced c.base 12 u .x10 0#64
  let f := jumpAdvanced c.base 13 v c.stop
  let m := prepared c.base 11 t
  have stableM := stable.put .nextPC (sequentialTarget c.base 11) rfl
  have step5 : ClosedSingle c p s 11 t u := by
    intro writes safe
    obtain ⟨stable', image'⟩ := peerContext stable loaded writes safe
    let w := applyPeerWrites t writes
    let before := prepared c.base 11 w
    have stableBefore := stable'.put .nextPC (sequentialTarget c.base 11) rfl
    have knownOut : before.regs.get? .x13 = some c.output := by
      simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using out
    have readV : (rX_bits (.Regidx 10)).run before = .ok value before := by
      have known : before.regs.get? .x10 = some value := by
        simpa (disch := decide) only [before, w, prepared, read_put_other, applyPeerWrites_regs] using register
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read before .x10 value known]
    have storeEffect := execute_store_value before _ value
      readV (Libp2p.ShellPollSet.RISCV64.output_vmem_from_RAM (b.write before stableBefore) b.outputAligned knownOut)
    have pc' : w.regs.get? .PC = some (sitePC c.base 11) := by
      simpa only [w, applyPeerWrites_regs] using pc
    have each := retire_site (siteAt_mem 11) (sitePC c.base 11) (sequentialTarget c.base 11) pc'
      storeEffect (read_put _ _ _)
    have step := (one b stable' image' pc' each).step
    have apart : ∀ z ∈ writes, ∀ i < 8, z.1 ≠ p.physical c.output + BitVec.ofNat 64 i :=
      fun z member => (safe z member).2.2.2.1
    simpa only [w, before, u, observe_peers, stored, prepared, put_peers,
      patchWord_commute_peers _ _ _ writes apart] using step
  have stableU := (stable_patch b stableM value).put .PC (sequentialTarget c.base 11) rfl
  have imageU := image_patched (t := m) b loaded value
  have pcU : u.regs.get? .PC = some (sitePC c.base 12) := by
    rw [← next_pc c.base 11 12 (by decide)]
    exact read_put _ _ _
  have step6 : ClosedSingle c p s 12 u v := closedWrite b stableU imageU 12 pcU .x10 0 (by decide)
    (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableV := stable_write stableU c.base 12 .x10 0 (by decide)
  have pcV : v.regs.get? .PC = some (sitePC c.base 13) := by
    rw [← next_pc c.base 12 13 (by decide)]
    exact read_put _ _ _
  have step7 : ClosedSingle c p s 13 v f := by
    apply closedJump b stableV imageU 13 pcV c.stop
    intro m stablePrepared regs
    have profile := b.profile m stablePrepared
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 13) := by
      rw [regs]
      exact read_put _ _ _
    exact Libp2p.VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 13)
      linkM next b.returnEven ⟨profile.1, profile.2.1⟩
  have edge5 : observe c.base (siteAt 11) t = expectedEvent c p s 11 := by
    change Observation.mk _ _ ((t.regs.get? .x13).map fun q => (q, 8)) = _
    rw [out]
    rfl
  have edge6 : observe c.base (siteAt 12) u = expectedEvent c p s 12 := rfl
  have edge7 : observe c.base (siteAt 13) v = expectedEvent c p s 13 := rfl
  have retire := step5.cons (step6.cons (step7.cons (.done f (read_put _ _ _))))
  rw [edge5, edge6, edge7] at retire
  refine ⟨f, retire, stable_branch stableV c.base 13 c.stop, ?_, ?_⟩
  · simp (disch := decide) only [f, v, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  · exact patchWord_mem_congr m t _ _ rfl





set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argList : s.regs.get? .x10 = some c.list)
    (argIndex : s.regs.get? .x11 = some c.input)
    (argState : s.regs.get? .x12 = some c.state)
    (argOutput : s.regs.get? .x13 = some c.output)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p s) s (path.map (expectedEvent c p s)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧
      f.mem = (patchWord s (p.physical c.output) (c.result p s)).mem := by
  let t0 := s
  let index := c.index p s
  let shift := index <<< (2 : Nat)
  let listAddress := c.listCell p s
  let peer := c.peer p s
  let table := c.start p s
  let start := c.state + table
  let product := peer * 184#64
  let slot := start + product
  let raw := word p s (c.flags p s)
  let result := c.result p s
  have stable0 := Stable.refl p s
  let t1 := writeAdvanced c.base 0 t0 .x11 index
  have step0 : ClosedSingle c p s 0 t0 t1 := by
    apply closedLoad b stable0 rfl loaded 0 pc0 0 (.Regidx 11) (.Regidx 11)
      .x11 (by decide) rfl c.input c.input (BitVec.add_zero _) (.inl ⟨rfl, rfl⟩) index rfl
    · intro m regs
      have known : m.regs.get? .x11 = some c.input := by
        rw [regs]
        simpa (disch := decide) only [t0, prepared, writeAdvanced, finishAt, read_put_other, read_put] using argIndex
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · intro m; rfl
  have stable1 := stable_write stable0 c.base 0 .x11 index (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x11 shift
  have step1 : ClosedSingle c p s 1 t1 t2 := by
    apply closedWrite b stable1 loaded 1 pc1 .x11 shift (by decide)
    intro m regs
    apply execute_slli2 _ _ index
    ·
      have known : m.regs.get? .x11 = some index := by
        rw [regs]
        simp (disch := decide) only [t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable2 := stable_write stable1 c.base 1 .x11 shift (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x10 listAddress
  have step2 : ClosedSingle c p s 2 t2 t3 := by
    apply closedWrite b stable2 loaded 2 pc2 .x10 listAddress (by decide)
    intro m regs
    apply execute_add (x := c.list) (y := shift)
    ·
      have known : m.regs.get? .x10 = some c.list := by
        rw [regs]
        simpa (disch := decide) only [t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put] using argList
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    ·
      have known : m.regs.get? .x11 = some shift := by
        rw [regs]
        simp (disch := decide) only [t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable3 := stable_write stable2 c.base 2 .x10 listAddress (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x10 peer
  have step3 : ClosedSingle c p s 3 t3 t4 := by
    exact closedListLoad b stable3 rfl loaded pc3 (by
      simp (disch := decide) only [t3, writeAdvanced, finishAt, read_put_other, read_put]
      rfl)
  have stable4 := stable_write stable3 c.base 3 .x10 peer (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x11 table
  have step4 : ClosedSingle c p s 4 t4 t5 := by
    apply closedLoad b stable4 rfl loaded 4 pc4 1328 (.Regidx 12) (.Regidx 11)
      .x11 (by decide) rfl c.state c.tableField rfl (.inr (.inr (.inl ⟨rfl, rfl⟩))) table rfl
    · intro m regs
      have known : m.regs.get? .x12 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · intro m; rfl
  have stable5 := stable_write stable4 c.base 4 .x11 table (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x11 start
  have step5 : ClosedSingle c p s 5 t5 t6 := by
    apply closedWrite b stable5 loaded 5 pc5 .x11 start (by decide)
    intro m regs
    apply execute_add (x := table) (y := c.state)
    ·
      have known : m.regs.get? .x11 = some table := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    ·
      have known : m.regs.get? .x12 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · rw [BitVec.add_comm table c.state]
      rfl
  have stable6 := stable_write stable5 c.base 5 .x11 start (by decide)
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x12 184#64
  have step6 : ClosedSingle c p s 6 t6 t7 := by
    apply closedWrite b stable6 loaded 6 pc6 .x12 184#64 (by decide)
    intro m _
    exact execute_addi m _ (.Regidx 0) (.Regidx 12) 184 0 rfl rfl
  have stable7 := stable_write stable6 c.base 6 .x12 184#64 (by decide)
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced c.base 7 t7 .x10 product
  have step7 : ClosedSingle c p s 7 t7 t8 := by
    apply closedWrite b stable7 loaded 7 pc7 .x10 product (by decide)
    intro m regs
    apply execute_multiply (x := peer) (y := 184#64)
    ·
      have known : m.regs.get? .x10 = some peer := by
        rw [regs]
        simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    ·
      have known : m.regs.get? .x12 = some 184#64 := by
        rw [regs]
        simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · rfl
  have stable8 := stable_write stable7 c.base 7 .x10 product (by decide)
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced c.base 8 t8 .x10 slot
  have step8 : ClosedSingle c p s 8 t8 t9 := by
    apply closedWrite b stable8 loaded 8 pc8 .x10 slot (by decide)
    intro m regs
    apply execute_add (x := product) (y := start)
    ·
      have known : m.regs.get? .x10 = some product := by
        rw [regs]
        simp (disch := decide) only [t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    ·
      have known : m.regs.get? .x11 = some start := by
        rw [regs]
        simp (disch := decide) only [t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rw [BitVec.add_comm product start]
      rfl
  have stable9 := stable_write stable8 c.base 8 .x10 slot (by decide)
  have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
    rw [← next_pc c.base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced c.base 9 t9 .x10 raw
  have step9 : ClosedSingle c p s 9 t9 t10 := by
    apply closedLoad b stable9 rfl loaded 9 pc9 72 (.Regidx 10) (.Regidx 10)
      .x10 (by decide) rfl slot (c.flags p s) (by unfold slot start product Call.flags; rfl) (.inr (.inr (.inr ⟨rfl, rfl⟩))) raw rfl
    · intro m regs
      have known : m.regs.get? .x10 = some slot := by
        rw [regs]
        simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable10 := stable_write stable9 c.base 9 .x10 raw (by decide)
  have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
    rw [← next_pc c.base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced c.base 10 t10 .x10 result
  have step10 : ClosedSingle c p s 10 t10 t11 := by
    apply closedWrite b stable10 loaded 10 pc10 .x10 result (by decide)
    intro m regs
    apply execute_andi m _ (.Regidx 10) (.Regidx 10) 1 raw
    ·
      have known : m.regs.get? .x10 = some raw := by
        rw [regs]
        simp (disch := decide) only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, prepared, writeAdvanced, finishAt, read_put_other, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · change (wX_bits (.Regidx 10) (raw &&& outboundMask)).run m = _
      rw [mask_outcome]
      rfl
  have stable11 := stable_write stable10 c.base 10 .x10 result (by decide)
  have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
    rw [← next_pc c.base 10 11 (by decide)]
    exact read_put _ _ _
  have output : t11.regs.get? .x13 = some c.output := by
    simpa (disch := decide) only [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0,
      writeAdvanced, finishAt, prepared, read_put_other] using argOutput
  have masked : t11.regs.get? .x10 = some result := by
    simp (disch := decide) only [t11, writeAdvanced, finishAt, read_put_other, read_put]
  obtain ⟨f, finish, kept, status, mem⟩ := suffix b stable11 loaded pc11 result output masked link
  have observed0 : observe c.base (siteAt 0) t0 = expectedEvent c p s 0 := by
    have known : t0.regs.get? .x11 = some c.input := by
      exact argIndex
    change Observation.mk _ _ ((t0.regs.get? .x11).map fun q => _) = _
    rw [known]
    rfl
  have observed3 : observe c.base (siteAt 3) t3 = expectedEvent c p s 3 := by
    have known : t3.regs.get? .x10 = some listAddress := by
      simp (disch := decide) only [t3, t2, t1, t0, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    change Observation.mk _ _ ((t3.regs.get? .x10).map fun q => _) = _
    rw [known]
    rfl
  have observed4 : observe c.base (siteAt 4) t4 = expectedEvent c p s 4 := by
    have known : t4.regs.get? .x12 = some c.state := by
      simpa (disch := decide) only [t4, t3, t2, t1, t0, writeAdvanced, finishAt, prepared, read_put_other, read_put] using argState
    change Observation.mk _ _ ((t4.regs.get? .x12).map fun q => _) = _
    rw [known]
    rfl
  have observed9 : observe c.base (siteAt 9) t9 = expectedEvent c p s 9 := by
    have known : t9.regs.get? .x10 = some slot := by
      simp (disch := decide) only [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    change Observation.mk _ _ ((t9.regs.get? .x10).map fun q => _) = _
    rw [known]
    rfl
  have observed1 : observe c.base (siteAt 1) t1 = expectedEvent c p s 1 := rfl
  have observed2 : observe c.base (siteAt 2) t2 = expectedEvent c p s 2 := rfl
  have observed5 : observe c.base (siteAt 5) t5 = expectedEvent c p s 5 := rfl
  have observed6 : observe c.base (siteAt 6) t6 = expectedEvent c p s 6 := rfl
  have observed7 : observe c.base (siteAt 7) t7 = expectedEvent c p s 7 := rfl
  have observed8 : observe c.base (siteAt 8) t8 = expectedEvent c p s 8 := rfl
  have observed10 : observe c.base (siteAt 10) t10 = expectedEvent c p s 10 := rfl
  have full := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (finish)))))))))))
  rw [observed0, observed1, observed2, observed3, observed4, observed5, observed6, observed7, observed8, observed9, observed10] at full
  exact ⟨f, full, kept, status, mem⟩

end Libp2p.ListOutbound.RISCV64
