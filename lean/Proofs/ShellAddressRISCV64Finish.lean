import Proofs.ShellAddressRISCV64IPv6

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (readX5 readX6 readX7 readX28 swappedPort swapped_port_low)
open ShellSize.RISCV64 (execute_andi)
open ShellRoom.RISCV64 (execute_or)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

theorem portableSwap (port : BitVec 16) : swappedPort (port.setWidth 64) = portablePort port := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  by_cases h : i < 16
  · have eq := congrArg (fun w : BitVec 16 => w.getLsbD i) (swapped_port_low (port.setWidth 64))
    simpa [portablePort, BitVec.getLsbD_setWidth, h, fit] using eq
  · have mask (j : Nat) (bounds : 8 ≤ j ∧ j < 64) : (255#64).getLsbD j = false := by
      have finite : ∀ j : Fin 64, 8 ≤ j.val → (255#64).getLsbD j.val = false := by decide +kernel
      exact finite ⟨j, bounds.2⟩ bounds.1
    have out : (ShellSockaddr.networkPort (port.setWidth 64)).getLsbD i = false := by
      apply BitVec.getLsbD_of_ge
      omega
    simp only [portablePort, swappedPort, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      mask i (by omega), mask (i - 8) (by omega), out, Bool.and_false, Bool.or_false]

theorem portSteps {p : Placement} {s t : Machine} {base input output length stop family lo hi : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (fields : Fields p s base input output length t family lo hi)
    (fit : 4 ≤ nativeExtent p s length) :
    ∃ u, Prefix p s base input output length stop (List.range' 26 6) t u ∧
      Ready p s base input output length 32 u ∧ u.mem = t.mem ∧
      u.regs.get? .x5 = some family ∧ u.regs.get? .x7 = some lo ∧ u.regs.get? .x28 = some hi ∧
      u.regs.get? .x6 = some (portablePort (value p s input length).port) := by
  let port := (value p s input length).port
  let word := port.setWidth 64
  let low := word &&& 255
  let left := low <<< 8
  let high := word >>> 8
  let right := high &&& 255
  let result := right ||| left
  let t26 := t
  let h26 := fields.ready.1
  let pc26 := fields.ready.2
  let t27 := writeAdvanced base 26 t26 .x6 word
  have e26 : ClosedSingle p s base input output length stop 26 t26 t27 := closedLoad b h26 26 pc26 2 2 (.inl rfl) fit
    (by decide) rfl (.Regidx 6) .x6 (by decide) rfl rfl (fun _ _ => rfl)
  have h27 := writeLive b h26 image 26 .x6 word rfl (by decide)
  have pc27 := next_written base 26 27 t26 .x6 word rfl
  have r27_6 : t27.regs.get? .x6 = some word := by
    simp (disch := decide) only [t27, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  let t28 := writeAdvanced base 27 t27 .x29 low
  have e27 : ClosedSingle p s base input output length stop 27 t27 t28 := by
    apply closed_write b h27.stable h27.image 27 pc27 .x29 _ (by decide)
    intro u regs
    exact execute_andi u _ (.Regidx 6) (.Regidx 29) 255 word
      (readX6 u _ (preparedRead regs .x6 _ (by decide) r27_6)) rfl
  have h28 := writeLive b h27 image 27 .x29 low rfl (by decide)
  have pc28 := next_written base 27 28 t27 .x29 low rfl
  have r28_29 : t28.regs.get? .x29 = some low := by
    simp (disch := decide) only [t28, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r28_6 : t28.regs.get? .x6 = some word := by
    simp (disch := decide) only [t28, writeAdvanced, finishAt, prepared, read_put_other, read_put, r27_6]
  let t29 := writeAdvanced base 28 t28 .x29 left
  have e28 : ClosedSingle p s base input output length stop 28 t28 t29 := closedShift b h28 28 pc28 true 8
    (.Regidx 29) (.Regidx 29) .x29 low left (by decide) (by decide) rfl
    (fun u regs => readX29 u _ (preparedRead regs .x29 _ (by decide) r28_29)) (fun _ => rfl)
  have h29 := writeLive b h28 image 28 .x29 left rfl (by decide)
  have pc29 := next_written base 28 29 t28 .x29 left rfl
  have r29_6 : t29.regs.get? .x6 = some word := by
    simp (disch := decide) only [t29, writeAdvanced, finishAt, prepared, read_put_other, read_put, r28_6]
  have r29_29 : t29.regs.get? .x29 = some left := by
    simp (disch := decide) only [t29, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  let t30 := writeAdvanced base 29 t29 .x6 high
  have e29 : ClosedSingle p s base input output length stop 29 t29 t30 := closedShift b h29 29 pc29 false 8
    (.Regidx 6) (.Regidx 6) .x6 word high (by decide) (by decide) rfl
    (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) r29_6)) (fun _ => rfl)
  have h30 := writeLive b h29 image 29 .x6 high rfl (by decide)
  have pc30 := next_written base 29 30 t29 .x6 high rfl
  have r30_6 : t30.regs.get? .x6 = some high := by
    simp (disch := decide) only [t30, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r30_29 : t30.regs.get? .x29 = some left := by
    simp (disch := decide) only [t30, writeAdvanced, finishAt, prepared, read_put_other, read_put, r29_29]
  let t31 := writeAdvanced base 30 t30 .x6 right
  have e30 : ClosedSingle p s base input output length stop 30 t30 t31 := by
    apply closed_write b h30.stable h30.image 30 pc30 .x6 _ (by decide)
    intro u regs
    exact execute_andi u _ (.Regidx 6) (.Regidx 6) 255 high
      (readX6 u _ (preparedRead regs .x6 _ (by decide) r30_6)) rfl
  have h31 := writeLive b h30 image 30 .x6 right rfl (by decide)
  have pc31 := next_written base 30 31 t30 .x6 right rfl
  have r31_6 : t31.regs.get? .x6 = some right := by
    simp (disch := decide) only [t31, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r31_29 : t31.regs.get? .x29 = some left := by
    simp (disch := decide) only [t31, writeAdvanced, finishAt, prepared, read_put_other, read_put, r30_29]
  let t32 := writeAdvanced base 31 t31 .x6 result
  have e31 : ClosedSingle p s base input output length stop 31 t31 t32 := by
    apply closed_write b h31.stable h31.image 31 pc31 .x6 _ (by decide)
    intro u regs
    exact execute_or u _ (.Regidx 6) (.Regidx 29) (.Regidx 6) right left
      (readX6 u _ (preparedRead regs .x6 _ (by decide) r31_6)) (readX29 u _ (preparedRead regs .x29 _ (by decide) r31_29)) rfl
  have h32 := writeLive b h31 image 31 .x6 result rfl (by decide)
  have pc32 := next_written base 31 32 t31 .x6 result rfl

  refine ⟨t32, single_cons h26 e26 (single_cons h27 e27 (single_cons h28 e28
    (single_cons h29 e29 (single_cons h30 e30 (single_cons h31 e31 Prefix.nil))))),
    ⟨h32, pc32⟩, rfl, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [t32, t31, t30, t29, t28, t27, t26, writeAdvanced, finishAt, prepared,
      read_put_other, fields.familyReg]
  · simp (disch := decide) only [t32, t31, t30, t29, t28, t27, t26, writeAdvanced, finishAt, prepared,
      read_put_other, fields.lowReg]
  · simp (disch := decide) only [t32, t31, t30, t29, t28, t27, t26, writeAdvanced, finishAt, prepared,
      read_put_other, fields.highReg]
  · have exactPort : result = portablePort port := portableSwap port
    simp (disch := decide) only [t32, writeAdvanced, finishAt, read_put_other, read_put, exactPort, port]

theorem finishStatus {p : Placement} {s t : Machine} {base input output length stop : Address}
    (ok : Bool) (b : Boundary p s base input output length stop)
    (ready : Ready p s base input output length (if ok then 36 else 38) t) :
    ∃ final, Prefix p s base input output length stop (if ok then [36,37] else [38,39]) t final ∧
      Stable p s final ∧ MemoryFrame p output s final ∧ final.regs.get? .PC = some stop ∧
      final.regs.get? .x10 = some (if ok then 0 else 2) ∧ final.mem = t.mem := by
  let i : Fin 40 := if ok then 36 else 38
  let j : Fin 40 := if ok then 37 else 39
  let status : Address := if ok then 0 else 2
  let z := writeAdvanced base i t .x10 status
  let final := jumpAdvanced base j z stop
  have one : ClosedSingle p s base input output length stop i t z := by
    apply closedImmediate b ready.1 i ready.2 .x10 (.Regidx 10) (if ok then 0 else 2) status (by decide)
    · cases ok <;> rfl
    · intro u; cases ok <;> rfl
  have stable := stable_write ready.1.stable base i .x10 status rfl
  have pc := next_written base i j t .x10 status (by cases ok <;> decide)
  have two : ClosedSingle p s base input output length stop j z final :=
    closed_return b stable ready.1.image j pc (by cases ok <;> rfl)
      ((stable.1.registers .x1 rfl).trans b.link)
  have observeReturn : observe base (siteAt j) z = publicEvent base input output length j.val := by
    cases ok <;> rfl
  have both :=  single_cons ready.1 one (Prefix.cons two observeReturn Prefix.nil)
  refine ⟨final, ?_, stable_jump stable base j stop, ready.1.frame, read_put _ _ _, ?_, rfl⟩
  · cases ok <;> exact both
  · simp (disch := decide) only [final, z, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put_other, read_put, status]


open ShellSockaddr.RISCV64 (patchWidth patch_mem patch_regs)

def writeAddress (p : Placement) (output : Address) (v : ShellSockaddr.AddressValue) (s : Machine) : Machine :=
  patchWidth 8 (patchWidth 8 (patchWidth 8 (patchWidth 8 s
    (p.physical (output + 0)) v.family) (p.physical (output + 8)) v.port)
    (p.physical (output + 16)) v.lowIP) (p.physical (output + 24)) v.highIP

theorem commit {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (v : ShellSockaddr.AddressValue) (port : v.port = portablePort (value p s input length).port)
    (fields : Fields p s base input output length t v.family v.lowIP v.highIP)
    (fit : 4 ≤ nativeExtent p s length) :
    ∃ final, Prefix p s base input output length stop (List.range' 26 12) t final ∧
      Stable p s final ∧ MemoryFrame p output s final ∧ final.regs.get? .PC = some stop ∧
      final.regs.get? .x10 = some 0 ∧ final.mem = (writeAddress p output v t).mem := by
  obtain ⟨t32, head, ready, mem, family, lo, hi, word⟩ := portSteps b image fields fit
  rw [← port] at word
  let h32 := ready.1
  let pc32 := ready.2
  have reg32 : t32.regs.get? .x5 = some v.family := by
    simpa (disch := decide) only [stored, prepared, patch_regs, read_put_other] using family
  let a32 := p.physical (output + BitVec.ofNat 64 0)
  let t33 := stored base 32 8 a32 v.family t32
  have store32 : ClosedSingle p s base input output length stop 32 t32 t33 := by
    have op := nativeStore b h32 32 pc32 0 8 (.inr (.inr rfl)) (by decide) (by decide) rfl
      (.Regidx 5) v.family (fun u regs => readX5 u _ (preparedRead regs .x5 _ (by decide) reg32)) rfl
    simpa only [t33, a32, BitVec.setWidth_eq] using op
  have h33 := storeLive b h32 image 32 8 a32 v.family (nativeOwned b 0 8 (by decide))
  have pc33 := next_store base 32 33 t32 8 a32 v.family rfl
  have mem32 : t33.mem = (patchWidth 8 t32 a32 v.family).mem :=
    patch_mem (prepared base 32 t32) t32 8 a32 v.family rfl
  have reg33 : t33.regs.get? .x6 = some v.port := by
    simpa (disch := decide) only [t33, stored, prepared, patch_regs, read_put_other] using word
  let a33 := p.physical (output + BitVec.ofNat 64 8)
  let t34 := stored base 33 8 a33 v.port t33
  have store33 : ClosedSingle p s base input output length stop 33 t33 t34 := by
    have op := nativeStore b h33 33 pc33 8 8 (.inr (.inr rfl)) (by decide) (by decide) rfl
      (.Regidx 6) v.port (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) reg33)) rfl
    simpa only [t34, a33, BitVec.setWidth_eq] using op
  have h34 := storeLive b h33 image 33 8 a33 v.port (nativeOwned b 8 8 (by decide))
  have pc34 := next_store base 33 34 t33 8 a33 v.port rfl
  have mem33 : t34.mem = (patchWidth 8 t33 a33 v.port).mem :=
    patch_mem (prepared base 33 t33) t33 8 a33 v.port rfl
  have reg34 : t34.regs.get? .x7 = some v.lowIP := by
    simpa (disch := decide) only [t33, t34, stored, prepared, patch_regs, read_put_other] using lo
  let a34 := p.physical (output + BitVec.ofNat 64 16)
  let t35 := stored base 34 8 a34 v.lowIP t34
  have store34 : ClosedSingle p s base input output length stop 34 t34 t35 := by
    have op := nativeStore b h34 34 pc34 16 8 (.inr (.inr rfl)) (by decide) (by decide) rfl
      (.Regidx 7) v.lowIP (fun u regs => readX7 u _ (preparedRead regs .x7 _ (by decide) reg34)) rfl
    simpa only [t35, a34, BitVec.setWidth_eq] using op
  have h35 := storeLive b h34 image 34 8 a34 v.lowIP (nativeOwned b 16 8 (by decide))
  have pc35 := next_store base 34 35 t34 8 a34 v.lowIP rfl
  have mem34 : t35.mem = (patchWidth 8 t34 a34 v.lowIP).mem :=
    patch_mem (prepared base 34 t34) t34 8 a34 v.lowIP rfl
  have reg35 : t35.regs.get? .x28 = some v.highIP := by
    simpa (disch := decide) only [t33, t34, t35, stored, prepared, patch_regs, read_put_other] using hi
  let a35 := p.physical (output + BitVec.ofNat 64 24)
  let t36 := stored base 35 8 a35 v.highIP t35
  have store35 : ClosedSingle p s base input output length stop 35 t35 t36 := by
    have op := nativeStore b h35 35 pc35 24 8 (.inr (.inr rfl)) (by decide) (by decide) rfl
      (.Regidx 28) v.highIP (fun u regs => readX28 u _ (preparedRead regs .x28 _ (by decide) reg35)) rfl
    simpa only [t36, a35, BitVec.setWidth_eq] using op
  have h36 := storeLive b h35 image 35 8 a35 v.highIP (nativeOwned b 24 8 (by decide))
  have pc36 := next_store base 35 36 t35 8 a35 v.highIP rfl
  have mem35 : t36.mem = (patchWidth 8 t35 a35 v.highIP).mem :=
    patch_mem (prepared base 35 t35) t35 8 a35 v.highIP rfl

  obtain ⟨final, tail, stable, frame, ret, status, writes⟩ := finishStatus true b ⟨h36, pc36⟩
  refine ⟨final, ?_, stable, frame, ret, status, ?_⟩
  · exact head.append (single_cons h32 store32 (single_cons h33 store33
      (single_cons h34 store34 (single_cons h35 store35 tail))))
  · rw [writes, mem35]
    have m35 := patch_mem t35 (patchWidth 8 t34 a34 v.lowIP) 8 a35 v.highIP mem34
    have m34 := patch_mem t34 (patchWidth 8 t33 a33 v.port) 8 a34 v.lowIP mem33
    have m33 := patch_mem t33 (patchWidth 8 t32 a32 v.family) 8 a33 v.port mem32
    have m32 := patch_mem t32 t 8 a32 v.family mem
    rw [m35]
    exact patch_mem _ _ 8 a35 v.highIP (m34.trans (patch_mem _ _ 8 a34 v.lowIP
      (m33.trans (patch_mem _ _ 8 a33 v.port m32))))

end Libp2p.ShellAddress.RISCV64
