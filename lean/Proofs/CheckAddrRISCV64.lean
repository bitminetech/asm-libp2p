import Proofs.CheckAddrRISCV64Boundary
import Proofs.CheckAddrRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Proofs.ShellSizeRISCV64Steps
import Proofs.CheckAddrRISCV64Interleavings

namespace Libp2p.CheckAddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.WakeAt.RISCV64 (input_vmem_from_RAM)
open Libp2p.ShellSize.RISCV64 (execute_andi)
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.VarintLength.RISCV64 (address_offset aligned_offset)

private theorem next_pc (base : Address) (i j : Fin 9)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private structure Single (c : Call) (i : Fin 9) (t u : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC c.base i)
  outside : t.regs.get? .PC ≠ some c.stop
  fetched : (LeanRV64D.Functions.fetch ()).run t = .ok (Encoding.fetchResult (siteAt i).encoding) t
  decoded : (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run t = .ok true u

private theorem one {c : Call} {p : Placement} {s t u : Machine} {i : Fin 9}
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
    (i : Fin 9) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 9) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
  rcases readable.2 with rfl | rfl
  · exact b.stateAligned
  · exact aligned_sum _ _ b.stateAligned rfl

theorem reader_byte {c : Call} {a : Address} (grant : Readable c a 8)
    (j : Nat) (hj : j < 8) :
    ∃ k < addressBytes, a + BitVec.ofNat 64 j = c.state + BitVec.ofNat 64 k := by
  rcases grant.2 with rfl | rfl
  · exact ⟨j, by unfold addressBytes; omega, rfl⟩
  · exact ⟨8 + j, by unfold addressBytes; omega, address_offset _ 8 j⟩

open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites mappedBytes_peers view_patch_peer put_patch_commute)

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

theorem prepared_regs_peers (base : Address) (i : Fin 9) (t : Machine) (writes : List (Address × BitVec 8)) :
    (prepared base i (applyPeerWrites t writes)).regs = (prepared base i t).regs := by
  simp only [prepared, put_peers, applyPeerWrites_regs]


private def ClosedSingle (c : Call) (p : Placement) (i : Fin 9) (t u : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base c.stop (observe c.base (siteAt i) t) (applyPeerWrites t writes) (applyPeerWrites u writes)

private theorem ClosedSingle.cons {c : Call} {p : Placement} {i : Fin 9} {t u f : Machine} {events : List Observation}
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

private theorem Single.step {c : Call} {i : Fin 9} {t u : Machine} (h : Single c i t u) :
    Step c.base c.stop (observe c.base (siteAt i) t) t u :=
  ⟨siteAt i, siteAt_mem i, h.outside, h.pc, h.fetched, h.decoded, h.retired, rfl⟩

private theorem observe_peers (s : Machine) (base : Address) (site : Site) (writes : List (Address × BitVec 8)) :
    observe base site (applyPeerWrites s writes) = observe base site s := by
  simp [observe, applyPeerWrites_regs]

private theorem closedWrite {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (i : Fin 9) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
    (i : Fin 9) (pc : t.regs.get? .PC = some (sitePC c.base i)) (target : Address)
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
    (i : Fin 9) (pc : t.regs.get? .PC = some (sitePC c.base i))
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
      obtain ⟨k, hk, same⟩ := reader_byte grant j hj
      rw [same]
      exact (safe w member).2.2.2 k hk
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

private theorem imageAfterWrite {p : Placement} {base : Address} {t : Machine}
    (i : Fin 9) (r : Register) (v : RegisterType r)
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base i t r v)) base :=
  MemStable.image (s := t) (t := writeAdvanced base i t r v) rfl loaded

private theorem readAdvancedSame (base : Address) (i : Fin 9) (t : Machine)
    (r : Register) (v : RegisterType r) (npc : .PC ≠ r) :
    (writeAdvanced base i t r v).regs.get? r = some v := by
  simp only [writeAdvanced, finishAt, read_put_other _ _ _ _ (Ne.symm npc), read_put]

private theorem readAdvancedOther (base : Address) (i : Fin 9) (t : Machine)
    (dst r : Register) (v : RegisterType dst) (npc : .PC ≠ r)
    (nnext : .nextPC ≠ r) (ndst : dst ≠ r) :
    (writeAdvanced base i t dst v).regs.get? r = t.regs.get? r := by
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (Ne.symm npc),
    read_put_other _ _ _ _ (Ne.symm nnext), read_put_other _ _ _ _ (Ne.symm ndst)]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0))
    (argState : s.regs.get? .x10 = some c.state)
    (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s (path.map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some (c.result p s) ∧ f.mem = s.mem := by
  let t0 := s
  let family := word p s c.familyField
  let port := word p s c.portField
  let masked := family &&& 0xfffffffffffffffd#64
  let familyTest := masked ^^^ 4#64
  let portTest := port >>> (16 : Nat)
  let bad := badBits family port
  let nonzero := Libp2p.ShellRoom.RISCV64.borrow 0 bad
  let answer := nonzero <<< (1 : Nat)
  have calculated : answer = c.result p s := by
    rw [Call.result, ← scalar_status]
    change (Libp2p.ShellRoom.RISCV64.borrow 0 bad <<< (1 : Nat)) = _
    have positive : (0#64 < bad) ↔ bad ≠ 0#64 := by
      rw [BitVec.lt_def]
      change 0 < bad.toNat ↔ bad ≠ 0#64
      constructor
      · intro h same
        rw [same] at h
        exact (Nat.lt_irrefl 0) h
      · intro h
        have diff : bad.toNat ≠ (0#64).toNat := fun same => h (BitVec.eq_of_toNat_eq same)
        change bad.toNat ≠ 0 at diff
        omega
    unfold Libp2p.ShellRoom.RISCV64.borrow
    change ((if 0#64 < bad then 1#64 else 0#64) <<< (1 : Nat)) =
      (if bad = 0#64 then 0#64 else 2#64)
    by_cases zero : bad = 0#64
    · rw [if_neg (fun h => positive.mp h zero)]
      change 0#64 = (if bad = 0#64 then 0#64 else 2#64)
      rw [if_pos zero]
    · rw [if_pos (positive.mpr zero)]
      change 2#64 = (if bad = 0#64 then 0#64 else 2#64)
      rw [if_neg zero]
  have stable0 := Stable.refl p s
  have image0 := loaded
  let t1 := writeAdvanced c.base 0 t0 .x11 family
  have step0 : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b stable0 image0 0 pc0 0 (.Regidx 10) (.Regidx 11) .x11 (by decide) rfl
      c.state c.familyField (BitVec.add_zero _) ⟨rfl, .inl rfl⟩ family rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t0, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable1 := stable_write stable0 c.base 0 .x11 family (by decide)
  have image1 : ImageMapped (p.view t1) c.base :=
    imageAfterWrite (p := p) (t := t0) 0 .x11 family image0
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x10).map fun ptr => (ptr, 8)) = _
    simp (disch := decide) only [t0, t0, readAdvancedOther, argState]
    rfl
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [← next_pc c.base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced c.base 1 t1 .x12 port
  have step1 : ClosedSingle c p 1 t1 t2 := by
    apply closedLoad b stable1 image1 1 pc1 8 (.Regidx 10) (.Regidx 12) .x12 (by decide) rfl
      c.state c.portField rfl ⟨rfl, .inr rfl⟩ port rfl
    · intro m regs
      have known : m.regs.get? .x10 = some c.state := by
        rw [regs]
        simpa (disch := decide) only [t1, t0, prepared, writeAdvanced, finishAt, read_put_other] using argState
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · intro m; rfl
  have stable2 := stable_write stable1 c.base 1 .x12 port (by decide)
  have image2 : ImageMapped (p.view t2) c.base :=
    imageAfterWrite (p := p) (t := t1) 1 .x12 port image1
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map fun ptr => (ptr + 8#64, 8)) = _
    simp (disch := decide) only [t1, t0, readAdvancedOther, argState]
    rfl
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [← next_pc c.base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced c.base 2 t2 .x11 masked
  have step2 : ClosedSingle c p 2 t2 t3 := by
    apply closedWrite b stable2 image2 2 pc2 .x11 masked (by decide)
    intro m regs
    apply execute_andi (value := family)
    · have known : m.regs.get? .x11 = some family := by
        rw [regs]
        simp (disch := decide) only [t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable3 := stable_write stable2 c.base 2 .x11 masked (by decide)
  have image3 : ImageMapped (p.view t3) c.base :=
    imageAfterWrite (p := p) (t := t2) 2 .x11 masked image2
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := rfl
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
    rw [← next_pc c.base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced c.base 3 t3 .x11 familyTest
  have step3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b stable3 image3 3 pc3 .x11 familyTest (by decide)
    intro m regs
    apply execute_xori (value := masked)
    · have known : m.regs.get? .x11 = some masked := by
        rw [regs]
        simp (disch := decide) only [t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable4 := stable_write stable3 c.base 3 .x11 familyTest (by decide)
  have image4 : ImageMapped (p.view t4) c.base :=
    imageAfterWrite (p := p) (t := t3) 3 .x11 familyTest image3
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := rfl
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
    rw [← next_pc c.base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced c.base 4 t4 .x12 portTest
  have step4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b stable4 image4 4 pc4 .x12 portTest (by decide)
    intro m regs
    apply shift_right (x := port)
    · have known : m.regs.get? .x12 = some port := by
        rw [regs]
        simp (disch := decide) only [t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · rfl
  have stable5 := stable_write stable4 c.base 4 .x12 portTest (by decide)
  have image5 : ImageMapped (p.view t5) c.base :=
    imageAfterWrite (p := p) (t := t4) 4 .x12 portTest image4
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
    rw [← next_pc c.base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced c.base 5 t5 .x11 bad
  have step5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b stable5 image5 5 pc5 .x11 bad (by decide)
    intro m regs
    apply Libp2p.ShellRoom.RISCV64.execute_or (x := familyTest) (y := portTest)
    · have known : m.regs.get? .x11 = some familyTest := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · have known : m.regs.get? .x12 = some portTest := by
        rw [regs]
        simp (disch := decide) only [t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · rfl
  have stable6 := stable_write stable5 c.base 5 .x11 bad (by decide)
  have image6 : ImageMapped (p.view t6) c.base :=
    imageAfterWrite (p := p) (t := t5) 5 .x11 bad image5
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
    rw [← next_pc c.base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced c.base 6 t6 .x10 nonzero
  have step6 : ClosedSingle c p 6 t6 t7 := by
    apply closedWrite b stable6 image6 6 pc6 .x10 nonzero (by decide)
    intro m regs
    apply Libp2p.ShellRoom.RISCV64.execute_sltu (x := 0) (y := bad)
    · rfl
    · have known : m.regs.get? .x11 = some bad := by
        rw [regs]
        simp (disch := decide) only [t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
        exact run_read m .x11 _ known
    · rfl
  have stable7 := stable_write stable6 c.base 6 .x10 nonzero (by decide)
  have image7 : ImageMapped (p.view t7) c.base :=
    imageAfterWrite (p := p) (t := t6) 6 .x10 nonzero image6
  have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
  have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
    rw [← next_pc c.base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced c.base 7 t7 .x10 answer
  have step7 : ClosedSingle c p 7 t7 t8 := by
    apply closedWrite b stable7 image7 7 pc7 .x10 answer (by decide)
    intro m regs
    apply shift_left (x := nonzero)
    · have known : m.regs.get? .x10 = some nonzero := by
        rw [regs]
        simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, t0, prepared, read_put_other, readAdvancedSame, readAdvancedOther, read_put]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
        exact run_read m .x10 _ known
    · rfl
  have stable8 := stable_write stable7 c.base 7 .x10 answer (by decide)
  have image8 : ImageMapped (p.view t8) c.base :=
    imageAfterWrite (p := p) (t := t7) 7 .x10 answer image7
  have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := rfl
  have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
    rw [← next_pc c.base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := jumpAdvanced c.base 8 t8 c.stop
  have step8 : ClosedSingle c p 8 t8 t9 := by
    apply closedJump b stable8 image8 8 pc8 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 8) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 8)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  have stable9 := stable_branch stable8 c.base 8 c.stop
  have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := rfl
  have retire := step0.cons <| step1.cons <| step2.cons <| step3.cons <| step4.cons <| step5.cons <| step6.cons <| step7.cons <| step8.cons <| .done t9 (read_put _ _ _)
  rw [event0, event1, event2, event3, event4, event5, event6, event7, event8] at retire
  refine ⟨t9, retire, stable9, ?_, rfl⟩
  simp (disch := decide) only [t9, t8, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  exact congrArg some calculated

end Libp2p.CheckAddr.RISCV64
