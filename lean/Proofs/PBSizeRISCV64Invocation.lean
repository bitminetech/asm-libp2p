import Proofs.PBSizeRISCV64Loop

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength (lengthAux lengthAux_pos reference_eq_lengthAux)
open Libp2p.VarintLength.RISCV64 (aligned_offset execute_return patchWord patchWord_mem_congr)

private theorem loadField {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (ptr : s.regs.get? .x10 = some f) :
    ClosedStep p base f l o 0 s
      (writeAdvanced base 0 s .x5 (mappedBytes (p.view s) f 8)) := by
  let i : Fin 22 := 0
  let address := f
  have isBorrowed : Borrowed f l address := Borrowed.field
  have isAligned : address.toNat % 8 = 0 := b.fieldAligned
  have accessed : access s i = publicAddress f l o i := ptr
  apply closed_write b stable loaded i pc .x5 _ (by decide) accessed
  intro writes safe
  let peer := applyPeerWrites s writes
  let t := prepared base i peer
  have peerStable := stable_peers stable writes (fun w m => (safe w m).1)
  have stableT := peerStable.put .nextPC (sequentialTarget base i) rfl
  obtain ⟨status, mode, atStatus, privilege, user, translation⟩ := b.dataProfile t stableT
  have reads : (rX_bits (.Regidx 10)).run t = .ok address t := by
    have known : t.regs.get? .x10 = some address := by
      dsimp only [t, peer]
      rw [peers_prepared_regs, prepared, read_put_other _ _ _ _ (by decide)]
      exact ptr
    simp [address, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x10 _ known]
  have vmem := input_vmem_from_RAM status mode atStatus privilege user translation
    (b.read t stableT address isBorrowed).ordinary isAligned (.Regidx 10) reads (BitVec.add_zero _)
    (b.readUnmasked t stableT address isBorrowed)
  have apart (w : Address × BitVec 8) (member : w ∈ writes) :
      ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    (safe w member).2.2.1
  have value : mappedBytes (p.view t) address 8 = mappedBytes (p.view s) address 8 :=
    VarintLength.RISCV64.mappedBytes_peers p s address 8 writes apart
  rw [value] at vmem
  have effect := Libp2p.ShellEntry.RISCV64.execute_load t 0 (.Regidx 10) (.Regidx 5)
    (mappedBytes (p.view s) address 8) (put t .x5 (mappedBytes (p.view s) address 8))
    (rfl) vmem
  exact effect


private theorem loadLength {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 1))
    (ptr : s.regs.get? .x11 = some l) :
    ClosedStep p base f l o 1 s
      (writeAdvanced base 1 s .x6 (mappedBytes (p.view s) l 8)) := by
  let i : Fin 22 := 1
  let address := l
  have isBorrowed : Borrowed f l address := Borrowed.length
  have isAligned : address.toNat % 8 = 0 := b.lengthAligned
  have accessed : access s i = publicAddress f l o i := ptr
  apply closed_write b stable loaded i pc .x6 _ (by decide) accessed
  intro writes safe
  let peer := applyPeerWrites s writes
  let t := prepared base i peer
  have peerStable := stable_peers stable writes (fun w m => (safe w m).1)
  have stableT := peerStable.put .nextPC (sequentialTarget base i) rfl
  obtain ⟨status, mode, atStatus, privilege, user, translation⟩ := b.dataProfile t stableT
  have reads : (rX_bits (.Regidx 11)).run t = .ok address t := by
    have known : t.regs.get? .x11 = some address := by
      dsimp only [t, peer]
      rw [peers_prepared_regs, prepared, read_put_other _ _ _ _ (by decide)]
      exact ptr
    simp [address, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x11 _ known]
  have vmem := input_vmem_from_RAM status mode atStatus privilege user translation
    (b.read t stableT address isBorrowed).ordinary isAligned (.Regidx 11) reads (BitVec.add_zero _)
    (b.readUnmasked t stableT address isBorrowed)
  have apart (w : Address × BitVec 8) (member : w ∈ writes) :
      ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    (safe w member).2.2.2.1
  have value : mappedBytes (p.view t) address 8 = mappedBytes (p.view s) address 8 :=
    VarintLength.RISCV64.mappedBytes_peers p s address 8 writes apart
  rw [value] at vmem
  have effect := Libp2p.ShellEntry.RISCV64.execute_load t 0 (.Regidx 11) (.Regidx 6)
    (mappedBytes (p.view s) address 8) (put t .x6 (mappedBytes (p.view s) address 8))
    (rfl) vmem
  exact effect


theorem setup {p : Placement} {s : Machine} {base f l o stop : Address}
    (b : Boundary p s base f l o stop) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (field : s.regs.get? .x10 = some f) (payload : s.regs.get? .x11 = some l) :
    let rawField := mappedBytes (p.view s) f 8
    let rawLength := mappedBytes (p.view s) l 8
    ∃ final, ClosedRun p base f l o [0, 1, 2, 3, 4, 5, 6] s final ∧
      final.regs.get? .PC = some (sitePC base (loopSite true 0)) ∧ Stable p s final ∧
      final.mem = s.mem ∧ final.regs.get? .x5 = some ((rawField <<< 3) ||| 2) ∧
      final.regs.get? .x6 = some rawLength ∧ final.regs.get? .x7 = some rawLength ∧
      final.regs.get? .x28 = some 2#64 ∧ final.regs.get? .x29 = some 128#64 := by
  let rawField := mappedBytes (p.view s) f 8
  let rawLength := mappedBytes (p.view s) l 8
  let a := writeAdvanced base 0 s .x5 rawField
  let c := writeAdvanced base 1 a .x6 rawLength
  let d := writeAdvanced base 2 c .x5 (rawField <<< 3)
  let e := writeAdvanced base 3 d .x5 ((rawField <<< 3) ||| 2)
  let g := writeAdvanced base 4 e .x7 rawLength
  let h := writeAdvanced base 5 g .x28 2#64
  let z := writeAdvanced base 6 h .x29 128#64
  have aStep : ClosedStep p base f l o 0 s a := loadField b (Stable.refl p s) loaded pc field
  have aStable := stable_write (Stable.refl p s) base 0 .x5 rawField rfl
  have aPC : a.regs.get? .PC = some (sitePC base 1) := by
    rw [← advance_pc base 0 1 (by decide)]
    exact read_put _ _ _
  have aLength := (aStable.1.registers .x11 rfl).trans payload
  have cStep : ClosedStep p base f l o 1 a c := loadLength b aStable loaded aPC aLength
  have cStable := stable_write aStable base 1 .x6 rawLength rfl
  have cPC : c.regs.get? .PC = some (sitePC base 2) := by
    rw [← advance_pc base 1 2 (by decide)]
    exact read_put _ _ _
  have dStep : ClosedStep p base f l o 2 c d := by
    apply closed_write_reg b cStable loaded 2 cPC .x5 _ (by decide) (by decide)
    intro u same
    apply execute_left
    rw [same]
    simp (disch := decide) only [writeAdvanced, prepared, read_put, read_put_other]
  have dStable := stable_write cStable base 2 .x5 (rawField <<< 3) rfl
  have dPC : d.regs.get? .PC = some (sitePC base 3) := by
    rw [← advance_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have eStep : ClosedStep p base f l o 3 d e := by
    apply closed_write_reg b dStable loaded 3 dPC .x5 _ (by decide) (by decide)
    intro u same
    apply execute_wire
    rw [same]
    simp (disch := decide) only [writeAdvanced, prepared, read_put, read_put_other]
  have eStable := stable_write dStable base 3 .x5 ((rawField <<< 3) ||| 2) rfl
  have ePC : e.regs.get? .PC = some (sitePC base 4) := by
    rw [← advance_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have gStep : ClosedStep p base f l o 4 e g := by
    apply closed_write_reg b eStable loaded 4 ePC .x7 _ (by decide) (by decide)
    intro u same
    apply execute_copy
    rw [same]
    simp (disch := decide) only [writeAdvanced, prepared, read_put, read_put_other]
  have gStable := stable_write eStable base 4 .x7 rawLength rfl
  have gPC : g.regs.get? .PC = some (sitePC base 5) := by
    rw [← advance_pc base 4 5 (by decide)]
    exact read_put _ _ _
  have hStep : ClosedStep p base f l o 5 g h := closed_write_reg b gStable loaded 5 gPC .x28 _ (by decide) (by decide) (fun _ _ => rfl)
  have hStable := stable_write gStable base 5 .x28 2#64 rfl
  have hPC : h.regs.get? .PC = some (sitePC base 6) := by
    rw [← advance_pc base 5 6 (by decide)]
    exact read_put _ _ _
  have zStep : ClosedStep p base f l o 6 h z := closed_write_reg b hStable loaded 6 hPC .x29 _ (by decide) (by decide) (fun _ _ => rfl)
  have zStable := stable_write hStable base 6 .x29 128#64 rfl
  have zPC : z.regs.get? .PC = some (sitePC base (loopSite true 0)) := by
    rw [← advance_pc base 6 (loopSite true 0) (by decide)]
    exact read_put _ _ _
  refine ⟨z, .next aStep (.next cStep (.next dStep (.next eStep (.next gStep (.next hStep
    (.next zStep (.refl _))))))), zPC, zStable, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [z, h, g, e, d, c, a, writeAdvanced, prepared, read_put, read_put_other] <;> rfl

private theorem return_step {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22) (which : i = 19 ∨ i = 21)
    (pc : s.regs.get? .PC = some (sitePC base i)) (link : s.regs.get? .x1 = some stop) :
    ClosedStep p base f l o i s (jumpAdvanced base i s stop) := by
  apply closed_jump b stable loaded i (by rcases which with rfl | rfl <;> decide) pc stop
  intro writes safe
  let u := prepared base i (applyPeerWrites s writes)
  have peersStable := stable_peers stable writes (fun w m => (safe w m).1)
  have profile := b.profile u (peersStable.put .nextPC (sequentialTarget base i) rfl)
  have link' : u.regs.get? .x1 = some stop := by
    dsimp only [u]
    rw [peers_prepared_regs, prepared, read_put_other _ _ _ _ (by decide), link]
  have effect := execute_return u stop (sequentialTarget base i) link' (read_put _ _ _)
    b.returnEven ⟨profile.1, profile.2⟩
  rcases which with rfl | rfl <;> exact effect

private theorem closed_store {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (pc : s.regs.get? .PC = some (sitePC base 17))
    (out : s.regs.get? .x12 = some o) (sum : Address) (known : s.regs.get? .x5 = some sum) :
    ClosedStep p base f l o 17 s (stored base (p.physical o) sum s) := by
  refine ⟨out, ?_⟩
  intro writes safe
  let peer := applyPeerWrites s writes
  let u := prepared base 17 peer
  obtain ⟨stillStable, stillLoaded⟩ := local_context stable loaded writes safe
  have ready := stillStable.put .nextPC (sequentialTarget base 17) rfl
  have out' : u.regs.get? .x12 = some o := by
    dsimp only [u, peer]
    rw [peers_prepared_regs, prepared, read_put_other _ _ _ _ (by decide), out]
  have sum' : u.regs.get? .x5 = some sum := by
    dsimp only [u, peer]
    rw [peers_prepared_regs, prepared, read_put_other _ _ _ _ (by decide), known]
  have atPC : peer.regs.get? .PC = some (sitePC base 17) := by simpa only [peer, peers_regs] using pc
  have store := execute_store u _ sum sum'
    (Libp2p.ShellEntry.RISCV64.output_vmem_from_RAM (b.write _ ready) b.outputAligned out')
  have retired := retire b stillStable stillLoaded 17 _ atPC store (read_put _ _ _)
  have apart (w : Address × BitVec 8) (member : w ∈ writes) :
      ∀ j < 8, w.1 ≠ p.physical o + BitVec.ofNat 64 j := (safe w member).2.2.2.2
  have commute : patchWord (applyPeerWrites (prepared base 17 s) writes) (p.physical o) sum =
      applyPeerWrites (patchWord (prepared base 17 s) (p.physical o) sum) writes :=
    VarintLength.RISCV64.patchWord_commute_peers _ _ _ _ apart
  have preparedPeer : u = applyPeerWrites (prepared base 17 s) writes := peers_put _ _ _ _
  rw [preparedPeer, commute, peers_put] at retired
  exact retired


theorem finish {p : Placement} {initial s : Machine} {base f l o stop : Address}
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (pc : s.regs.get? .PC = some (sitePC base 15))
    (out : s.regs.get? .x12 = some o) (link : s.regs.get? .x1 = some stop)
    (len count : Address) (length : s.regs.get? .x6 = some len) (counter : s.regs.get? .x28 = some count) :
    let sum := len + count
    let overflow := sum.toNat < len.toNat
    ∃ final, ClosedRun p base f l o (finishPath (decide overflow)) s final ∧
      Stable p initial final ∧ final.regs.get? .PC = some stop ∧
      final.regs.get? .x10 = some (if overflow then 5#64 else 0#64) ∧
      final.mem = if overflow then s.mem else (patchWord s (p.physical o) sum).mem := by
  let sum := len + count
  let a := writeAdvanced base 15 s .x5 sum
  have aStable := stable_write stable base 15 .x5 sum rfl
  have aStep : ClosedStep p base f l o 15 s a := by
    apply closed_write_reg b stable loaded 15 pc .x5 sum (by decide) (by decide)
    intro u same
    apply execute_sum
    · rw [same, prepared, read_put_other _ _ _ _ (by decide), length]
    · rw [same, prepared, read_put_other _ _ _ _ (by decide), counter]
  have aPC : a.regs.get? .PC = some (sitePC base 16) := by
    rw [← advance_pc base 15 16 (by decide)]
    exact read_put _ _ _
  let target := sitePC base 20
  have dest : sitePC base 16 + 12#64 = target := by
    simp [target, sitePC, siteAt, sites, BitVec.add_assoc] <;> rfl
  have even : Sail.BitVec.access target 0 = 0#1 := aligned_offset base b.even (siteAt 20).offset (by decide)
  have handler (writes : Writes) (safe : ∀ w ∈ writes, PeerSafe p base f l o w.1) :
      let u := prepared base 16 (applyPeerWrites a writes)
      (executeScalar (siteAt 16).scalar).run u =
        .ok (.Retire_Success ()) (if sum.toNat < len.toNat then put u .nextPC target else u) := by
    let u := prepared base 16 (applyPeerWrites a writes)
    have peersStable := stable_peers aStable writes (fun w h => (safe w h).1)
    have profile := b.profile u (peersStable.put .nextPC (sequentialTarget base 16) rfl)
    have regs := peers_prepared_regs base 16 a writes
    have atSum : u.regs.get? .x5 = some sum := by
      dsimp only [u]
      rw [regs]
      simp (disch := decide) only [a, writeAdvanced, prepared, read_put, read_put_other]
    have atLength : u.regs.get? .x6 = some len := by
      dsimp only [u]
      rw [regs]
      simp (disch := decide) only [a, writeAdvanced, prepared, read_put_other, length]
    have atPC : u.regs.get? .PC = some (sitePC base 16) := by
      simp only [u, regs, at_prepared aPC]
    have effect := execute_overflow_test u (sitePC base 16) sum len atPC atSum atLength
      (dest ▸ even) ⟨profile.1, profile.2⟩
    rw [dest] at effect
    exact effect
  dsimp only
  by_cases over : sum.toNat < len.toNat
  · rw [decide_eq_true over, if_pos over, if_pos over]
    let c := jumpAdvanced base 16 a target
    let d := writeAdvanced base 20 c .x10 5#64
    have cStep : ClosedStep p base f l o 16 a c := closed_jump b aStable loaded 16 (by decide) aPC target (fun w h => by
      simpa only [if_pos over] using handler w h)
    have cStable := stable_branch aStable base 16 target
    have cPC : c.regs.get? .PC = some (sitePC base 20) := read_put _ _ _
    have dStep : ClosedStep p base f l o 20 c d := closed_write_reg b cStable loaded 20 cPC .x10 _ (by decide) (by decide) (fun _ _ => rfl)
    have dStable := stable_write cStable base 20 .x10 5#64 rfl
    have dPC : d.regs.get? .PC = some (sitePC base 21) := by
      rw [← advance_pc base 20 21 (by decide)]
      exact read_put _ _ _
    have dLink : d.regs.get? .x1 = some stop := by
      simp (disch := decide) only [d, c, a, writeAdvanced, jumpAdvanced, prepared, read_put_other, link]
    have ret := return_step b dStable loaded 21 (Or.inr rfl) dPC dLink
    refine ⟨_, .next aStep (.next cStep (.next dStep (.next ret (.refl _)))),
      stable_branch dStable _ _ _, read_put _ _ _, ?_, rfl⟩
    simp (disch := decide) only [jumpAdvanced, writeAdvanced, prepared, read_put, read_put_other]
  · rw [decide_eq_false over, if_neg over, if_neg over]
    let c := fallthrough base 16 a
    let d := stored base (p.physical o) sum c
    let e := writeAdvanced base 18 d .x10 0#64
    have cStep : ClosedStep p base f l o 16 a c := closed_fallthrough b aStable loaded 16 (by decide) aPC (fun w h => by
      simpa only [if_neg over] using handler w h)
    have cStable := stable_fallthrough aStable base 16
    have cPC : c.regs.get? .PC = some (sitePC base 17) := by
      rw [← advance_pc base 16 17 (by decide)]
      exact read_put _ _ _
    have ready := cStable.put .nextPC (sequentialTarget base 17) rfl
    have out' : c.regs.get? .x12 = some o := by
      simp (disch := decide) only [c, a, fallthrough, writeAdvanced, prepared, read_put_other, out]
    have sum' : c.regs.get? .x5 = some sum := by
      simp (disch := decide) only [c, a, fallthrough, writeAdvanced, prepared, read_put_other, read_put]
    have dStep : ClosedStep p base f l o 17 c d := closed_store b cStable loaded cPC out' sum sum'
    have dStable := (stable_patch b ready sum).put .PC (sequentialTarget base 17) rfl
    have dLoaded : ImageMapped (p.view d) base := image_patched b loaded sum
    have dPC : d.regs.get? .PC = some (sitePC base 18) := by
      rw [← advance_pc base 17 18 (by decide)]
      exact read_put _ _ _
    have eStep : ClosedStep p base f l o 18 d e := closed_write_reg b dStable dLoaded 18 dPC .x10 _ (by decide) (by decide) (fun _ _ => rfl)
    have eStable := stable_write dStable base 18 .x10 0#64 rfl
    have ePC : e.regs.get? .PC = some (sitePC base 19) := by
      rw [← advance_pc base 18 19 (by decide)]
      exact read_put _ _ _
    have eLink : e.regs.get? .x1 = some stop := by
      exact (eStable.1.registers .x1 rfl).trans (stable.1.registers .x1 rfl).symm |>.trans link
    have ret := return_step b eStable dLoaded 19 (Or.inl rfl) ePC eLink
    refine ⟨_, .next aStep (.next cStep (.next dStep (.next eStep (.next ret (.refl _))))),
      stable_branch eStable _ _ _, read_put _ _ _, ?_, ?_⟩
    · simp (disch := decide) only [jumpAdvanced, writeAdvanced, prepared, read_put, read_put_other]
    · exact patchWord_mem_congr (prepared base 17 c) s _ _ rfl

theorem path_bound (field length : UInt64) : (invocationPath field length).length ≤ 86 := by
  have count := overhead_bound field length
  have k := VarintLength.reference_pos (key field)
  have l := VarintLength.reference_pos length
  simp only [invocationPath, List.length_append, List.length_cons, List.length_nil, loopPath_length]
  have finish : (finishPath (decide (2^64 ≤ size field length))).length ≤ 5 := by
    unfold finishPath
    split <;> decide
  omega

theorem invocation {p : Placement} {s : Machine} {base f l o stop : Address}
    (b : Boundary p s base f l o stop) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (field : s.regs.get? .x10 = some f) (payload : s.regs.get? .x11 = some l)
    (out : s.regs.get? .x12 = some o) (link : s.regs.get? .x1 = some stop) :
    let field := UInt64.ofBitVec (mappedBytes (p.view s) f 8)
    let length := UInt64.ofBitVec (mappedBytes (p.view s) l 8)
    ∃ final, ClosedRun p base f l o (invocationPath field length) s final ∧
      Stable p s final ∧ final.regs.get? .PC = some stop ∧
      final.regs.get? .x10 = some (sizeStatus field length) ∧
      final.mem = match result field length with
        | none => s.mem
        | some value => (patchWord s (p.physical o) value.toBitVec).mem := by
  let rawField := mappedBytes (p.view s) f 8
  let rawLength := mappedBytes (p.view s) l 8
  let fieldWord := UInt64.ofBitVec rawField
  let lengthWord := UInt64.ofBitVec rawLength
  let fieldKey := key fieldWord
  obtain ⟨a, aRun, aPC, aStable, aMem, aKey, aLength, aCursor, aCount, aThreshold⟩ :=
    setup b loaded pc field payload
  have keyHere : a.regs.get? .x5 = some fieldKey.toBitVec := by
    have equivalent : UInt64.ofNat rawField.toNat = fieldWord := by
      apply UInt64.toNat.inj
      exact Nat.mod_eq_of_lt rawField.isLt
    rw [aKey, key_word, equivalent]
  have bound (x : Address) : x.toNat < 128^10 := by have := x.isLt; omega
  obtain ⟨c, cRun, cPC, cStable, cFrame, cCount⟩ :=
    run_loop true b aStable (MemStable.image aMem loaded) aPC fieldKey.toBitVec 2#64
      keyHere aCount aThreshold 10 (by decide) (bound _)
  have cLen : c.regs.get? .x7 = some rawLength :=
    (cFrame.2 .x7 (by decide) (by decide) (by decide) (by decide)).trans aCursor
  have cThreshold : c.regs.get? .x29 = some 128#64 :=
    (cFrame.2 .x29 (by decide) (by decide) (by decide) (by decide)).trans aThreshold
  have cMem : c.mem = s.mem := cFrame.1.trans aMem
  obtain ⟨d, dRun, dPC, dStable, dFrame, dCount⟩ :=
    run_loop false b cStable (MemStable.image cMem loaded) cPC rawLength _ cLen cCount cThreshold
      10 (by decide) (bound _)
  have dLength : d.regs.get? .x6 = some rawLength :=
    (dFrame.2 .x6 (by decide) (by decide) (by decide) (by decide)).trans
      ((cFrame.2 .x6 (by decide) (by decide) (by decide) (by decide)).trans aLength)
  let overhead := BitVec.ofNat 64 (VarintLength.reference fieldKey + VarintLength.reference lengthWord)
  have count : d.regs.get? .x28 = some overhead := by
    rw [dCount]
    change some ((BitVec.ofNat 64 2 + BitVec.ofNat 64 (lengthAux fieldKey.toNat 10 - 1)) +
      BitVec.ofNat 64 (lengthAux lengthWord.toNat 10 - 1)) = _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    simp only [reference_eq_lengthAux]
    have x := lengthAux_pos 10 fieldKey.toNat (by decide)
    have y := lengthAux_pos 10 lengthWord.toNat (by decide)
    omega
  have dMem : d.mem = s.mem := dFrame.1.trans cMem
  obtain ⟨final, last, finalStable, returned, status, mem⟩ := finish b dStable
    (MemStable.image dMem loaded) dPC ((dStable.1.registers .x12 rfl).trans out)
    ((dStable.1.registers .x1 rfl).trans link) rawLength overhead dLength count
  have pack := pack_output fieldWord lengthWord overhead rfl
  have overflow : (rawLength + overhead).toNat < rawLength.toNat ↔ 2^64 ≤ size fieldWord lengthWord := by
    rw [add_overflow]
    exact pack.1.trans (by omega)
  have overflowBit : decide ((rawLength + overhead).toNat < rawLength.toNat) =
      decide (2^64 ≤ size fieldWord lengthWord) := by
    cases h : decide (2^64 ≤ size fieldWord lengthWord)
    · exact decide_eq_false (fun over => of_decide_eq_false h (overflow.mp over))
    · exact decide_eq_true (overflow.mpr (of_decide_eq_true h))
  rw [overflowBit] at last
  have run := ((aRun.trans cRun).trans dRun).trans last
  refine ⟨final, ?_, finalStable, returned, ?_, ?_⟩
  · simpa [invocationPath, reference_eq_lengthAux, fieldWord, fieldKey, lengthWord] using run
  · change final.regs.get? .x10 = some (sizeStatus fieldWord lengthWord)
    by_cases over : (rawLength + overhead).toNat < rawLength.toNat
    · rw [status, if_pos over, sizeStatus, result, if_neg (Nat.not_lt.mpr (overflow.mp over))]
      rfl
    · have fits := Nat.lt_of_not_ge (fun ge => over (overflow.mpr ge))
      rw [status, if_neg over, sizeStatus, result, if_pos fits]
      rfl
  · change final.mem = match result fieldWord lengthWord with
      | none => s.mem
      | some value => (patchWord s (p.physical o) value.toBitVec).mem
    by_cases over : (rawLength + overhead).toNat < rawLength.toNat
    · rw [mem, if_pos over, dMem, result, if_neg (Nat.not_lt.mpr (overflow.mp over))]
    · have fits := Nat.lt_of_not_ge (fun ge => over (overflow.mpr ge))
      rw [mem, if_neg over, result, if_pos fits]
      change (patchWord d (p.physical o) (lengthWord.toBitVec + overhead)).mem = _
      rw [pack.2]
      exact patchWord_mem_congr _ _ _ _ dMem

theorem Run.first_return {base : Address} {trace : List (Fin 22)} {s final : Machine} {stop : Address}
    (run : Run base trace s final) (returned : final.regs.get? .PC = some stop)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    FirstReturn base stop trace s final := by
  induction run with
  | refl => exact .done returned
  | @next i trace start mid final head _ ih =>
    cases head with
    | step atPC fetched decoded retired =>
      have notYet : start.regs.get? .PC ≠ some stop := by
        rw [atPC]
        exact fun h => outside (siteAt i) (siteAt_mem i) (Option.some.inj h)
      exact .next notYet (.step atPC fetched decoded retired) (ih returned)

end Libp2p.PBSize.RISCV64
