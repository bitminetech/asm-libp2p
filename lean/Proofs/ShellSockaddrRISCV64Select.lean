import Proofs.ShellSockaddrRISCV64Prepare

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites aligned_offset)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

theorem selectFamily {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (h : Live p s t base input output length) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7))
    (family : t.regs.get? .x5 = some (addressValue p s input).family)
    (port : t.regs.get? .x6 = some (swappedPort (addressValue p s input).port)) :
    ∃ u, Live p s u base input output length ∧
      u.mem = (clearNative p s output).mem ∧
      u.regs.get? .PC = some (sitePC base (if isIPv6 p s input then 22 else 13)) ∧
      u.regs.get? .x6 = some (swappedPort (addressValue p s input).port) ∧
      Prefix p base input output length stop (List.range' 7 6) t u := by
  let a7 := p.physical (output + BitVec.ofNat 64 0)
  let t8 := stored base 7 8 a7 0 t
  have step7 : ClosedSingle p base input output length stop 7 t t8 :=
    nativeStore b h 7 pc 0 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 0) 0
      (fun _ _ => rfl) rfl
  have h8 := storeLive b h loaded 7 8 a7 0 (nativeOwned b 0 8 (by decide))
  have pc8 := next_store base 7 8 t 8 a7 0 (by decide)
  let a8 := p.physical (output + BitVec.ofNat 64 8)
  let t9 := stored base 8 8 a8 0 t8
  have step8 : ClosedSingle p base input output length stop 8 t8 t9 :=
    nativeStore b h8 8 pc8 8 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 0) 0
      (fun _ _ => rfl) rfl
  have h9 := storeLive b h8 loaded 8 8 a8 0 (nativeOwned b 8 8 (by decide))
  have pc9 := next_store base 8 9 t8 8 a8 0 (by decide)
  let a9 := p.physical (output + BitVec.ofNat 64 16)
  let t10 := stored base 9 8 a9 0 t9
  have step9 : ClosedSingle p base input output length stop 9 t9 t10 :=
    nativeStore b h9 9 pc9 16 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 0) 0
      (fun _ _ => rfl) rfl
  have h10 := storeLive b h9 loaded 9 8 a9 0 (nativeOwned b 16 8 (by decide))
  have pc10 := next_store base 9 10 t9 8 a9 0 (by decide)
  let a10 := p.physical (output + BitVec.ofNat 64 24)
  let t11 := stored base 10 8 a10 0 t10
  have step10 : ClosedSingle p base input output length stop 10 t10 t11 :=
    nativeStore b h10 10 pc10 24 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 0) 0
      (fun _ _ => rfl) rfl
  have h11 := storeLive b h10 loaded 10 8 a10 0 (nativeOwned b 24 8 (by decide))
  have pc11 := next_store base 10 11 t10 8 a10 0 (by decide)

  let t12 := writeAdvanced base 11 t11 .x28 6
  have step11 : ClosedSingle p base input output length stop 11 t11 t12 :=
    closedImmediate b h11 11 pc11 .x28 (.Regidx 28) 6 6 (by decide) rfl (fun _ => rfl)
  have h12 := writeLive b h11 loaded 11 .x28 6 rfl (by decide)
  have pc12 := next_written base 11 12 t11 .x28 6 (by decide)
  let v6 := isIPv6 p s input
  let target := sitePC base (if v6 then 22 else 13)
  let after := if v6 then put (prepared base 12 t12) .nextPC target else prepared base 12 t12
  let u := put after .PC target
  have checked : ((addressValue p s input).family = 6#64) ↔ v6 = true := by
    simp [v6, isIPv6]
  have step12 : ClosedSingle p base input output length stop 12 t12 u := by
    intro writes safe
    obtain ⟨stable', imageHere⟩ := local_context h12.stable h12.image writes safe
    let patched := applyPeerWrites t12 writes
    let v := prepared base 12 patched
    have atPC : patched.regs.get? .PC = some (sitePC base 12) := by
      simpa only [patched, applyPeerWrites_regs] using pc12
    have prepPC : v.regs.get? .PC = some (sitePC base 12) := by
      rw [show v = put patched .nextPC (sequentialTarget base 12) from rfl,
        read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)]
      exact atPC
    have regs : v.regs = (prepared base 12 t12).regs := prepared_regs_peers base 12 t12 writes
    have rd : (rX_bits (.Regidx 5#5)).run v = .ok (addressValue p s input).family v := by
      apply readX5
      rw [regs]
      simpa (disch := decide) only [prepared, t12, t11, t10, t9, t8, writeAdvanced, finishAt,
        stored, patch_regs, read_put_other] using family
    have six : (rX_bits (.Regidx 28#5)).run v = .ok 6 v := by
      apply readX28
      rw [regs]
      simp (disch := decide) only [prepared, t12, writeAdvanced, finishAt, read_put, read_put_other]
    have aligned : Sail.BitVec.access (sitePC base 22) 0 = 0#1 := aligned_offset base b.even 76 (by decide)
    have branchTarget : sitePC base 12 + sign_extend (m := 64) 32#13 = sitePC base 22 := by
      change base + 44#64 + 32#64 = base + 76#64
      rw [BitVec.add_assoc]
      rfl
    have profile := (b.profile v (stable'.put .nextPC (sequentialTarget base 12) rfl)).1
    have handler := executeBranch v (sitePC base 12) _ (sitePC base 22) prepPC rd six branchTarget aligned profile
    let revised := if v6 then put v .nextPC target else v
    have execution : (executeScalar (siteAt 12).scalar).run v = .ok (.Retire_Success ()) revised := by
      change (execute_BTYPE 32 (.Regidx 28) (.Regidx 5) .BEQ).run v = _
      rw [handler]
      unfold revised target
      cases selected : v6
      · have absent : (addressValue p s input).family ≠ 6#64 := fun same => by
          have contradiction := checked.mp same
          rw [selected] at contradiction
          contradiction
        simp only [absent, if_false, selected, Bool.false_eq_true]
      · have present := checked.mpr selected
        simp only [present, if_true, selected]
    have next : revised.regs.get? .nextPC = some target := by
      cases selected : v6
      · have adjacent := next_pc base 12 13 (by decide)
        simpa only [revised, v, prepared, selected, Bool.false_eq_true, if_false, target, adjacent] using
          read_put patched .nextPC (sequentialTarget base 12)
      · simpa only [revised, selected, if_true] using read_put v .nextPC target
    have result := actual_step b stable' imageHere 12 atPC target execution next
    have together : put revised .PC target = applyPeerWrites u writes := by
      unfold u after revised v patched
      cases selected : v6 <;> simp only [selected, Bool.false_eq_true, if_false, if_true, prepared, put_peers]
    simpa only [patched, observe_peers, together] using result
  have stableAfter : Libp2p.ShellRoom.RISCV64.Stable p s u := by
    unfold u after
    cases v6
    · exact (h12.stable.put .nextPC (sequentialTarget base 12) rfl).put .PC target rfl
    · exact ((h12.stable.put .nextPC (sequentialTarget base 12) rfl).put .nextPC target rfl).put .PC target rfl
  have memAfter : u.mem = t11.mem := by unfold u after; cases v6 <;> rfl
  have outFrame : MemoryFrame p output length s u := by
    intro a apart
    rw [memAfter]
    exact h11.frame a apart
  have inputArg : u.regs.get? .x10 = some input := by
    unfold u after
    cases v6 <;> simp (disch := decide) only [prepared, if_true, Bool.false_eq_true, if_false, read_put_other] <;> exact h12.inputArg
  have hu := Live.keep b stableAfter outFrame inputArg loaded
  have mem : u.mem = (clearNative p s output).mem := by
    rw [memAfter]
    unfold clearNative
    change (patchWidth 8 (prepared base 10 t10) a10 0).mem = _
    let z1 := patchWidth 8 s a7 0
    let z2 := patchWidth 8 z1 a8 0
    let z3 := patchWidth 8 z2 a9 0
    have first : t8.mem = z1.mem := patch_mem (prepared base 7 t) s 8 a7 0 same
    have second : t9.mem = z2.mem := patch_mem (prepared base 8 t8) z1 8 a8 0 first
    have third : t10.mem = z3.mem := patch_mem (prepared base 9 t9) z2 8 a9 0 second
    have fourth := patch_mem (prepared base 10 t10) z3 8 a10 0 third
    simpa [a7, a8, a9, a10, z1, z2, z3] using fourth
  have portAfter : u.regs.get? .x6 = some (swappedPort (addressValue p s input).port) := by
    unfold u after
    cases v6 <;> simpa (disch := decide) only [prepared, if_true, Bool.false_eq_true, if_false,
      t12, t11, t10, t9, t8, writeAdvanced, finishAt, stored, patch_regs, read_put_other] using port
  exact ⟨u, hu, mem, read_put _ _ _, portAfter,
    single_cons h step7 (single_cons h8 step8 (single_cons h9 step9
      (single_cons h10 step10 (single_cons h11 step11 (single_cons h12 step12 Prefix.nil)))))⟩

end Libp2p.ShellSockaddr.RISCV64
