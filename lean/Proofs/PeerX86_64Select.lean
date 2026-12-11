import Proofs.PeerX86_64Gate

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

def afterCall (s : Cpu) (g : Geometry) : Cpu :=
  Slot.X86_64.finalState (afterSetup s) (slotTable g)

def gate (t : Cpu) : Cpu :=
  let a := loadFinish t .rax 72
  let b := testRax a
  let c := step ⟨.jcc .e 18, 2⟩ b
  if a.regs.rax = 0 then c else
    selectState (compareState (zeroFinish (addRax (loadFinish c .rcx 56)) .rdx))

theorem leaf_loaded {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : @Entry placement base s extent g) : @HasImage placement base (leafMemory base s g) :=
  image_agree (leaf_agree e.wrapperFrame) e.wrapper

theorem dataState {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : @Entry placement base s extent g) (present : rawResult s g ≠ 0) :
    let word := (leafMemory base s g).readSize .d (resultAddr s g)
    word.toNat < 2^32 ∧
      (if word = 1#64 then rawResult s g else 0) = result s g := by
  let readHeader := fun off => s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off)
  let handle := s.mem.readSize .q s.regs.rsi
  obtain ⟨_, _, fits, bound⟩ := candidate_bounds e.valid readHeader handle present
  have address : resultAddr s g = s.regs.rdi + BitVec.ofNat 64 ((rawResult s g).toNat + 4) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, ← BitVec.add_assoc]
    rfl
  have rawNat : (rawResult s g).toNat = Slot.lookup (slotTable g) readHeader handle := by
    change (BitVec.ofNat 64 (Slot.lookup (slotTable g) readHeader handle)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have same : Agree (leafMemory base s g) s.mem
      (s.regs.rdi + BitVec.ofNat 64 ((rawResult s g).toNat + 4)) 4 := by
    intro a span
    exact leaf_agree e.stateFrame a (subspan (by rw [rawNat]; omega) span)
  have word : (leafMemory base s g).readSize .d (resultAddr s g) = s.mem.readSize .d (resultAddr s g) := by
    rw [address]
    exact Mem.readN_congr _ _ _ 4 (fun i hi => same _ ⟨i,hi,rfl⟩)
  dsimp only
  rw [word]
  change (s.mem.readSize .d (s.regs.rdi + rawResult s g + 4#64)).toNat < 2^32 ∧ _
  rw [upper_word]
  have value : (s.mem.readSize .q (s.regs.rdi + rawResult s g) >>> 32).toNat =
      Slot.Header.live (readHeader (rawResult s g).toNat) := by
    simp only [readHeader, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Slot.Header.live]
  constructor
  · rw [value]
    have bound := (readHeader (rawResult s g).toNat).isLt
    unfold Slot.Header.live
    omega
  · have compare : (s.mem.readSize .q (s.regs.rdi + rawResult s g) >>> 32) = 1#64 ↔
        Slot.Header.live (readHeader (rawResult s g).toNat) = connected.toNat := by
      rw [← BitVec.toNat_inj, value]
      rfl
    unfold result
    rw [checked_result_word e.valid]
    change _ = if rawResult s g = 0 then 0 else
      if Slot.Header.live (readHeader (rawResult s g).toNat) = connected.toNat then rawResult s g else 0
    change (if s.mem.readSize .d (s.regs.rdi + rawResult s g + 4#64) = 1#64 then
      rawResult s g else 0) = _
    rw [upper_word]

    simp only [if_neg present, compare]

set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
theorem gate_steps {base : Val} {s t : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (pc : t.rip = base + 65#64) (stack : t.regs.rsp = frame s)
    (live : t.ms = none) (mem : t.mem = leafMemory base s g) :
    Retires base
      ([(base + 65#64, [(false, slot s 7, 8)]), (base + 70#64, []), (base + 73#64, [])] ++
        (if rawResult s g = 0 then [] else
          [(base + 75#64, [(false, slot s 5, 8)]), (base + 80#64, []), (base + 83#64, []),
           (base + 85#64, [(false, resultAddr s g, 4)]), (base + 89#64, [])]))
      t (gate t) ∧ (gate t).rip = base + 93#64 ∧ (gate t).regs.rsp = frame s ∧
      (gate t).regs.rax = result s g ∧ (gate t).ms = none ∧ (gate t).mem = leafMemory base s g := by
  let a := loadFinish t .rax 72
  let b := testRax a
  let c := step ⟨.jcc .e 18, 2⟩ b
  have image : HasImage base t.mem := mem ▸ leaf_loaded e
  have addr (i : Nat) : t.regs.rsp + BitVec.ofNat 64 i =
      privateStack s + BitVec.ofNat 64 (8+i) := by rw [stack, frame_offset]
  have aReg : a.regs.rax = rawResult s g := by
    change t.mem.readSize .q (t.regs.rsp + 72#64) = _
    rw [addr 72, mem]
    exact raw_cached base s g
  have aPC : a.rip = base + 70#64 := by
    change t.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 73#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc]; rfl
  have aStep : Step base t a (base + 65#64, [(false, slot s 7, 8)]) := by
    refine atSite 12 image live pc (load_finish t live .rax 72) ?_
    change (t.rip, [(false, t.regs.rsp + 0#64 + 72#64, 8)]) = _
    rw [pc, BitVec.add_zero, addr 72]
    rfl
  have bStep : Step base a b (base + 70#64, []) := by
    refine atSite 13 image live aPC (test_rax a live) ?_
    change (a.rip, []) = _
    rw [aPC]
  have cEffect (absent : Bool) (eq : (rawResult s g == 0) = absent) :
      c = if absent then b.setRip (base + 93#64) else b.setRip (base + 75#64) := by
    have flag : b.flags.zf = absent := by rw [show b.flags.zf = _ from test_zero a, aReg, eq]
    have jump : b.rip + 2#64 + 18#64 = base + 93#64 := by
      rw [bPC, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have next : b.rip + 2#64 = base + 75#64 := by rw [bPC, BitVec.add_assoc]; rfl
    unfold c
    rw [branch_absent b live, flag, jump, next]
    cases absent <;> simp [Cpu.setRipChecked, Cpu.setRip, e.joinPC]
  have cStep : Step base b c (base + 73#64, []) :=
    atSite 14 image live bPC rfl (by change (b.rip, []) = _; rw [bPC])
  by_cases absent : rawResult s g = 0
  · have branch := cEffect true (by simp only [absent, beq_self_eq_true])
    have eq : gate t = b.setRip (base + 93#64) := by
      unfold gate
      change (if a.regs.rax = 0 then c else _) = _
      rw [aReg, if_pos absent]
      exact branch
    have rejected : result s g = 0 := by
      unfold result
      rw [checked_result_word e.valid]
      exact if_pos absent
    rw [eq, ← show c = b.setRip (base + 93#64) from branch]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [if_pos absent, List.append_nil]
      exact .next aStep (.next bStep (.next cStep (.done _)))
    all_goals rw [branch]
    · rfl
    · exact stack
    · exact aReg.trans (absent.trans rejected.symm)
    · exact live
    · exact mem
  · have branch := cEffect false (beq_eq_false_iff_ne.mpr absent)
    let d := loadFinish c .rcx 56
    let f := addRax d
    let h := zeroFinish f .rdx
    let j := compareState h
    let k := selectState j
    have gateEq : gate t = k := by
      unfold gate
      change (if a.regs.rax = 0 then c else k) = k
      rw [aReg, if_neg absent]
    have cMem : c.mem = t.mem := by rw [branch]; rfl
    have cPC : c.rip = base + 75#64 := by rw [branch]; rfl
    have cLive : c.ms = none := by rw [branch]; exact live
    have cSP : c.regs.rsp = t.regs.rsp := by rw [branch]; rfl
    have cRaw : c.regs.rax = rawResult s g := by rw [branch]; exact aReg
    have frameNode : c.regs.rsp + 56#64 = slot s 5 := by rw [cSP, addr 56]; rfl
    have dNode : d.regs.rcx = s.regs.rdi := by
      change c.mem.readSize .q (c.regs.rsp + 56#64) = _
      rw [frameNode, cMem, mem, cached base s g 5 (by decide)]
      rfl
    have dPC : d.rip = base + 80#64 := by
      change c.rip + 5#64 = _
      rw [cPC, BitVec.add_assoc]; rfl
    have fPC : f.rip = base + 83#64 := by
      change d.rip + 3#64 = _
      rw [dPC, BitVec.add_assoc]; rfl
    have hPC : h.rip = base + 85#64 := by
      change f.rip + 2#64 = _
      rw [fPC, BitVec.add_assoc]; rfl
    have jPC : j.rip = base + 89#64 := by
      change h.rip + 4#64 = _
      rw [hPC, BitVec.add_assoc]; rfl
    have recordAddress : h.regs.rcx + 4#64 = resultAddr s g := by
      change d.regs.rcx + c.regs.rax + 4#64 = _
      rw [dNode, cRaw]
      rfl
    have readState : h.mem.readSize .d (h.regs.rcx + 4#64) =
        (leafMemory base s g).readSize .d (resultAddr s g) := by
      rw [recordAddress]
      change c.mem.readSize .d (resultAddr s g) = _
      rw [cMem, mem]
    have oldCode : HasImage base c.mem := cMem.symm ▸ image
    have dStep : Step base c d (base + 75#64, [(false, slot s 5, 8)]) := by
      refine atSite 15 oldCode cLive cPC (load_finish c cLive .rcx 56) ?_
      change (c.rip, [(false, c.regs.rsp + 0#64 + 56#64, 8)]) = _
      rw [cPC, BitVec.add_zero, frameNode]
    have fStep : Step base d f (base + 80#64, []) := by
      refine atSite 16 oldCode cLive dPC (add_rax d cLive) ?_
      change (d.rip, []) = _
      rw [dPC]
    have hStep : Step base f h (base + 83#64, []) := by
      refine atSite 17 oldCode cLive fPC (zero_finish f cLive .rdx) ?_
      change (f.rip, []) = _
      rw [fPC]
    have jStep : Step base h j (base + 85#64, [(false, resultAddr s g, 4)]) := by
      refine atSite 18 oldCode cLive hPC (cmp_state h cLive) ?_
      change (h.rip, [(false, h.regs.rcx + 0#64 + 4#64, 4)]) = _
      rw [hPC, BitVec.add_zero, recordAddress]
    have kStep : Step base j k (base + 89#64, []) := by
      refine atSite 19 oldCode cLive jPC (select_state j cLive) ?_
      change (j.rip, []) = _
      rw [jPC]
    have kPC : k.rip = base + 93#64 := by
      change j.rip + 4#64 = _
      rw [jPC, BitVec.add_assoc]; rfl
    have kRax : k.regs.rax = result s g := by
      obtain ⟨width, value⟩ := dataState e absent
      change (if j.flags.zf then c.regs.rax else 0) = _
      rw [cmp_zero h _ readState width, cRaw]
      simpa only [beq_iff_eq] using value
    rw [gateEq]
    refine ⟨?_, kPC, ?_, kRax, cLive, cMem.trans mem⟩
    · simp only [if_neg absent, List.append_assoc]
      exact .next aStep (.next bStep (.next cStep (.next dStep (.next fStep
        (.next hStep (.next jStep (.next kStep (.done _))))))))
    · change c.regs.rsp = _
      exact cSP.trans stack

end Libp2p.Peer.X86_64
