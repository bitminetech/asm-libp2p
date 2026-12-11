import Proofs.ShellSockaddrRISCV64Result

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellRoom.RISCV64 (Stable)
set_option maxHeartbeats 4500000

theorem commitAddress {p : Placement} {s t : Machine} {base input output length stop : Address} (v6 : Bool)
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (h : Live p s t base input output length) (pc : t.regs.get? .PC = some (sitePC base (lengthSite v6))) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output length stop) t
        ((List.range' (lengthSite v6).val 4).map (publicEvent base input output length)) final ∧
      Stable p s final ∧ MemoryFrame p output length s final ∧
      final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWidth 8 t (p.physical length) (nativeLength v6)).mem := by
  let i := lengthSite v6
  let j := lengthStoreSite v6
  let k := statusSite v6
  let l := returnSite v6
  let value := nativeLength v6
  let u := writeAdvanced base i t .x7 value
  have stepU : ClosedSingle p base input output length stop i t u := by
    apply closedImmediate b h i pc .x7 (.Regidx 7) (if v6 then 28 else 16) value (by decide)
    · cases v6 <;> rfl
    · intro m; cases v6 <;> rfl
  have hu := writeLive b h loaded i .x7 value rfl (by decide)
  have pcU := next_written base i j t .x7 value (by cases v6 <;> decide)
  let w := stored base j 8 (p.physical length) value u
  have valU : u.regs.get? .x7 = some value := by
    simp (disch := decide) only [u, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stepW : ClosedSingle p base input output length stop j u w :=
    outputLength b hu j pcU value valU (by cases v6 <;> rfl)
  have hw := storeLive b hu loaded j 8 (p.physical length) value (lengthOwned b)
  have pcW := next_store base j k u 8 (p.physical length) value (by cases v6 <;> decide)
  let z := writeAdvanced base k w .x10 0#64
  have stepZ : ClosedSingle p base input output length stop k w z := by
    apply closedImmediate b hw k pcW .x10 (.Regidx 10) 0 0 (by decide)
    · cases v6 <;> rfl
    · intro m; rfl
  have stableZ := stable_write hw.stable base k .x10 0#64 (by decide)
  have pcZ := next_written base k l w .x10 0#64 (by cases v6 <;> decide)
  let final := jumpAdvanced base l z stop
  have stepFinal : ClosedSingle p base input output length stop l z final :=
    closed_return b stableZ hw.image l pcZ (by cases v6 <;> rfl)
      ((stableZ.1.registers .x1 rfl).trans b.link)
  have evI := observe_public (base := base) i h.inputArg h.outputArg h.lengthArg
  have evJ := observe_public (base := base) j hu.inputArg hu.outputArg hu.lengthArg
  have evK := observe_public (base := base) k hw.inputArg hw.outputArg hw.lengthArg
  have evL : observe base (siteAt l) z = publicEvent base input output length l.val := by cases v6 <;> rfl
  have run := stepU.cons (stepW.cons (stepZ.cons (stepFinal.cons (ClosedExecution.done final (read_put _ _ _)))))
  rw [evI, evJ, evK, evL] at run
  refine ⟨final, ?_, stable_jump stableZ base l stop, hw.frame, ?_, ?_⟩
  · cases v6 <;> exact run
  · simp (disch := decide) only [final, z, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patch_mem (prepared base j u) t 8 (p.physical length) value rfl

theorem invoke {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output length stop) s
        (publicTrace base input output length (isIPv6 p s input)) final ∧
      Stable p s final ∧ MemoryFrame p output length s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (referenceState p s input output length).mem := by
  obtain ⟨t, ht, same, pc, family, port, pre⟩ := computePort b loaded
  obtain ⟨u, hu, clear, selectedPC, swapped, select⟩ := selectFamily b loaded ht same pc family port
  have prelude := pre.append select
  cases selector : isIPv6 p s input with
  | false =>
    obtain ⟨a, ha, apc, amem, fieldRun⟩ := fields false b loaded hu (by simpa only [selector] using selectedPC) swapped
    obtain ⟨c, hc, cpc, cmem, copyRun⟩ := copy4 b loaded ha apc
    obtain ⟨final, tail, stable, frame, status, mem⟩ := commitAddress false b loaded hc cpc
    refine ⟨final, prelude _ _ (fieldRun _ _ (copyRun _ _ tail)), stable, frame, status, ?_⟩
    let ip := (addressValue p s input).lowIP.setWidth 32
    let f1 (m : Machine) := patchWidth 2 m (p.physical output) (familyPrefix .linux false)
    let f2 (m : Machine) := patchWidth 2 m (p.physical (output + 2)) (networkPort (addressValue p s input).port)
    let ref := clearNative p s output
    have m1 : (f1 u).mem = (f1 ref).mem := patch_mem _ _ _ _ _ clear
    have m2 : a.mem = (f2 (f1 ref)).mem := amem.trans (patch_mem _ _ _ _ _ m1)
    have m3 : c.mem = (patchWidth 4 (f2 (f1 ref)) (p.physical (output + 4)) ip).mem :=
      cmem.trans (patch_mem _ _ _ _ _ m2)
    have value : resultLength (addressValue p s input) = nativeLength false := by
      change nativeLength (isIPv6 p s input) = _
      rw [selector]
    rw [mem, referenceState]
    simp only [selector, Bool.false_eq_true, ↓reduceIte, value]
    exact patch_mem _ _ _ _ _ m3
  | true =>
    obtain ⟨a, ha, apc, amem, fieldRun⟩ := fields true b loaded hu (by simpa only [selector] using selectedPC) swapped
    obtain ⟨c, hc, cpc, cmem, copyRun⟩ := copy6 b loaded ha apc
    obtain ⟨final, tail, stable, frame, status, mem⟩ := commitAddress true b loaded hc cpc
    refine ⟨final, prelude _ _ (fieldRun _ _ (copyRun _ _ tail)), stable, frame, status, ?_⟩
    let adr := addressValue p s input
    let f1 (m : Machine) := patchWidth 2 m (p.physical output) (familyPrefix .linux true)
    let f2 (m : Machine) := patchWidth 2 m (p.physical (output + 2)) (networkPort adr.port)
    let ip1 (m : Machine) := patchWidth 8 m (p.physical (output + 8)) adr.lowIP
    let ip2 (m : Machine) := patchWidth 8 m (p.physical (output + 16)) adr.highIP
    let ref := clearNative p s output
    have m1 : (f1 u).mem = (f1 ref).mem := patch_mem _ _ _ _ _ clear
    have m2 : a.mem = (f2 (f1 ref)).mem := amem.trans (patch_mem _ _ _ _ _ m1)
    have m3 : (ip1 a).mem = (ip1 (f2 (f1 ref))).mem := patch_mem _ _ _ _ _ m2
    have m4 : c.mem = (ip2 (ip1 (f2 (f1 ref)))).mem := cmem.trans (patch_mem _ _ _ _ _ m3)
    have value : resultLength (addressValue p s input) = nativeLength true := by
      change nativeLength (isIPv6 p s input) = _
      rw [selector]
    rw [mem, referenceState]
    simp only [selector, ↓reduceIte, value]
    exact patch_mem _ _ _ _ _ m4

end Libp2p.ShellSockaddr.RISCV64
