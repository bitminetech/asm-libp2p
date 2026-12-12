import Proofs.OnAppScoreARM64Finish

namespace Libp2p.OnAppScore.ARM64

open Arm64
open Slot.ARM64 (x3 x4 x5)
open Handle.ARM64 (load write store)
open MplexHeader.ARM64 (sp_alignment)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

omit peerPlacement in
theorem eval_load_args (base : Val) (t : State)
    (align : t.spAligned = true)
    (r0 : t.mem.canRead (t.sp + 16#64) 8 = true)
    (r1 : t.mem.canRead (t.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[7]! t =
      ((t.writeReg64 x4 (t.mem.read64 (t.sp + 16#64))).writeReg64 x5
        (t.mem.read64 (t.sp + 16#64 + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, State.writeReg, checkRegSPAligned, AddrMode.baseReg, align, r0, r1, Memory.readSized]

omit peerPlacement in
theorem eval_read_score (base : Val) (t : State)
    (r : t.mem.canRead (t.readReg64 x5 + 8#64) 8 = true) :
    (program base).evalInst instructions[8]! t = load t x6 (t.readReg64 x5 + 8#64) := by
  change t.mem.canRead (t.regs.read 5#5 + 8#64) 8 = true at r
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    evalAddrMode, State.readReg64, State.writeReg, checkRegSPAligned,
    AddrMode.baseReg, r, Memory.readSized, load]

omit peerPlacement in
theorem eval_add_offset (base : Val) (t : State) :
    (program base).evalInst instructions[9]! t =
      write t x4 (t.readReg64 x4 + t.readReg64 x3) := by
  change (t.writeReg64 x4 (evalAddSub .W64 .ADD (t.readReg64 x4)
    (t.readReg64 x3 <<< 0) none).1).advancePC = _
  have add_exact (a b : Val) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.add_comm]
  simp only [BitVec.shiftLeft_zero, add_exact, write]

omit peerPlacement in
theorem eval_write_score (base : Val) (t : State)
    (grant : t.mem.canWrite (t.readReg64 x4 + 120#64) 8 = true) :
    (program base).evalInst instructions[10]! t =
      store t (t.readReg64 x4 + 120#64) (t.readReg64 x6) := by
  change t.mem.canWrite (t.regs.read 4#5 + 120#64) 8 = true at grant
  simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    evalAddrMode, State.readReg64, State.writeReg, checkRegSPAligned, AddrMode.baseReg,
    grant, Memory.writeSized, store]

theorem store_steps {base s extent g t} (e : Entry base s extent g)
    (sp : t.sp = frame s) (live : t.status = .Running)
    (mem : t.mem = peerMemory base s g)
    (hit : result s g ≠ 0) :
    let a := (afterLookup base s g t).setPC (site base 7)
    Retires base [(site base 7, [(frame s + 16#64, 8, false), (frame s + 24#64, 8, false)]),
      (site base 8, [(input s + 8#64, 8, false)]), (site base 9, []),
      (site base 10, [(scoreAddress s g, 8, true)])] a
      (afterUpdate base s g (afterLookup base s g t)) := by
  let a := (afterLookup base s g t).setPC (site base 7)
  let b := ((a.writeReg64 x4 (node s)).writeReg64 x5 (input s)).setPC (site base 8)
  let c := (b.writeReg64 x6 (bits s)).setPC (site base 9)
  let d := (c.writeReg64 x4 (node s + result s g)).setPC (site base 10)
  have asp : a.sp = frame s := sp
  have amem : a.mem = peerMemory base s g := mem
  have alignment := (sp_alignment a).mpr (asp ▸ frame_aligned e)
  have w2 : a.mem.canRead (a.sp + 16#64) 8 = true := by
    rw [amem, asp]
    exact peer_canRead base s g _ _ (stack_read e 2)
  have off : a.sp + 16#64 + 8#64 = frame s + 24#64 := by rw [asp, BitVec.add_assoc]; rfl
  have w3 : a.mem.canRead (a.sp + 16#64 + 8#64) 8 = true := by
    rw [amem, off]
    exact peer_canRead base s g _ _ (stack_read e 3)
  have h2 : a.mem.read64 (a.sp + 16#64) = node s := by
    rw [amem, asp]
    exact (peer_word base s g 2).trans (before_word s 2)
  have h3 : a.mem.read64 (a.sp + 16#64 + 8#64) = input s := by
    rw [amem, off]
    exact (peer_word base s g 3).trans (before_word s 3)
  have p0 : Step base a b (site base 7, [(frame s + 16#64, 8, false), (frame s + 24#64, 8, false)]) := by
    refine retireAt 7 (amem.symm ▸ peer_loaded e) live rfl ?_ ?_ ?_
    · refine ⟨?_, fun _ => alignment⟩
      intro p n w member
      change (p,n,w) ∈ [(a.sp + 16#64,8,false),(a.sp + 16#64 + 8#64,8,false)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact w2
      · exact w3
    · refine (eval_load_args base a alignment w2 w3).trans ?_
      rw [h2,h3]
      change ((a.writeReg64 x4 (node s)).writeReg64 x5 (input s)).setPC (site base 7 + 4#64) = _
      rw [nextSite]
    · change (site base 7, [(a.sp + 16#64,8,false),(a.sp + 16#64 + 8#64,8,false)]) = _
      rw [off,asp]
  have b5 : b.readReg64 x5 = input s := by
    simp [b, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have bmem : b.mem = peerMemory base s g := mem
  have wscore : b.mem.canRead (b.readReg64 x5 + 8#64) 8 = true := by
    rw [b5,bmem]
    exact peer_canRead base s g _ _ e.scoreRead
  have p1 : Step base b c (site base 8, [(input s + 8#64,8,false)]) := by
    refine retireAt 8 (bmem.symm ▸ peer_loaded e) live rfl ?_ ?_ ?_
    · refine ⟨?_, ?_⟩
      · intro p n w member
        change (p,n,w) ∈ [(b.readReg64 x5 + 8#64, 8, false)] at member
        simp only [List.mem_singleton, Prod.mk.injEq] at member
        rcases member with ⟨rfl,rfl,rfl⟩
        exact wscore
      · intro eq
        cases eq
    · refine (eval_read_score base b wscore).trans ?_
      have readEq : b.mem.read64 (b.readReg64 x5 + 8#64) = bits s := by
        rw [b5,bmem]
        exact score_value e
      unfold load
      rw [readEq]
      change (b.writeReg64 x6 (bits s)).setPC (site base 8 + 4#64) = _
      rw [nextSite]
    · change (site base 8, [(b.readReg64 x5 + 8#64,8,false)]) = _
      rw [b5]
  have c4 : c.readReg64 x4 = node s := by
    simp [c, b, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, x6]
  have c3 : c.readReg64 x3 = result s g := by
    simp [c, b, a, afterLookup, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, x6]
  have p2 : Step base c d (site base 9, []) := by
    refine retireAt 9 (mem.symm ▸ peer_loaded e) live rfl
      ⟨(fun _ _ _ h => nomatch h), True.intro⟩ ?_ rfl
    refine (eval_add_offset base c).trans ?_
    rw [c4,c3]
    exact congrArg ((c.writeReg64 x4 (node s + result s g)).setPC) (nextSite base 9)
  have d4 : d.readReg64 x4 = node s + result s g := by
    simp [d, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have d6 : d.readReg64 x6 = bits s := by
    simp [d, c, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, x6]
  have writable : d.mem.canWrite (d.readReg64 x4 + 120#64) 8 = true := by
    obtain ⟨offset, _, size, address⟩ := hit_bounds e.valid hit
    rw [d4]
    change d.mem.canWrite (scoreAddress s g) 8 = true
    have dmem : d.mem = peerMemory base s g := mem
    rw [dmem, peer_canWrite, address]
    exact e.stateWrite offset size
  have p3 : Step base d (afterUpdate base s g (afterLookup base s g t)) (site base 10, [(scoreAddress s g,8,true)]) := by
    refine retireAt 10 (mem.symm ▸ peer_loaded e) live rfl ?_ ?_ ?_
    · refine ⟨?_, ?_⟩
      · intro p n w member
        change (p,n,w) ∈ [(d.readReg64 x4 + 120#64, 8, true)] at member
        simp only [List.mem_singleton, Prod.mk.injEq] at member
        rcases member with ⟨rfl,rfl,rfl⟩
        exact writable
      · intro eq
        cases eq
    · refine (eval_write_score base d writable).trans ?_
      rw [d4,d6]
      have dmem : d.mem = peerMemory base s g := mem
      simp only [store, afterUpdate, updated, if_neg hit, scoreAddress, dmem]
      change ((d.setMem ((peerMemory base s g).write64 (node s + result s g + 120#64) (bits s))).setPC
        (site base 10 + 4#64)) = _
      rw [nextSite]
      rfl
    · change (site base 10, [(d.readReg64 x4 + 120#64,8,true)]) = _
      rw [d4]
      rfl
  exact .next p0 (.next p1 (.next p2 (.next p3 (.done _))))

end Libp2p.OnAppScore.ARM64
