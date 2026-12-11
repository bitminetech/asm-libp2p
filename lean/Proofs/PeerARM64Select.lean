import Proofs.PeerARM64Gate

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader.ARM64 (sp_alignment)
open Handle.ARM64 (load write)

variable [placement : Placement]

private abbrev x9 : Reg := .gpr 9

def selected (base : Val) (s t : State) (g : Geometry) : State :=
  (if rawResult s g = 0 then
      t.writeReg64 .x0 0
    else
      let header := (leafMemory s g).read32 (resultAddr s g)
      let a := t.writeReg64 .x0 (rawResult s g)
      let b := a.writeReg64 x9 (node s)
      let c := b.writeReg64 x9 (node s + rawResult s g)
      let regs := c.writeReg64 x9 (header.zeroExtend 64)
      (regs.setPState (Slot.ARM64.compare32 (header.zeroExtend 64) 1)).writeReg64 .x0
        (result s g)).setPC (site base 19)

theorem gate_steps {base : Val} {s t : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (pc : t.pc = site base 12) (sp : t.sp = frame s)
    (live : t.status = .Running) (mem : t.mem = leafMemory s g) :
    Retires base ([(site base 12, [(slot s 7, 8, false)]), (site base 13, [])] ++
      (if rawResult s g = 0 then [] else
        [(site base 14, [(slot s 5, 8, false)]), (site base 15, []),
         (site base 16, [(resultAddr s g, 4, false)]), (site base 17, []),
         (site base 18, [])])) t (selected base s t g) := by
  have image := mem ▸ leaf_wrapper e
  have stackAlign : t.spAligned = true := by
    apply (sp_alignment t).mpr
    rw [sp]
    exact sp_ok e
  have readSlot (i : StackWord) : t.mem.canRead (slot s i) 8 = true :=
    mem ▸ leaf_canRead s g _ _ (e.stackRead i)
  let a := (t.writeReg64 .x0 (rawResult s g)).setPC (site base 13)
  have a_step : Step base t a (site base 12, [(slot s 7, 8, false)]) := by
    have address : t.sp + 56#64 = slot s 7 := by rw [sp]; rfl
    have grant : t.mem.canRead (t.sp + 56#64) 8 = true := by rw [address]; exact readSlot 7
    refine retireAt 12 image live pc ?_ ?_ ?_
    · refine ⟨?_, fun _ => stackAlign⟩
      intro p n w member
      change (p,n,w) ∈ [(t.sp + 56#64, 8, false)] at member
      simp only [List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩
      exact grant
    · change (program base).evalInst instructions[12]! t = a
      rw [loadRaw base t stackAlign grant]
      change (t.writeReg64 .x0 (t.mem.read64 (t.sp + 56#64))).setPC (t.pc + 4#64) = a
      rw [address, mem, raw_cached, pc, nextSite]
    · change (t.pc, [(t.sp + 56#64, 8, false)]) = _
      rw [pc, address]
  have noAccess (u : State) (inst : Instr) (empty : (observed u inst).2 = [])
      (aligned : u.spAligned = true) : granted u inst := by
    refine ⟨?_, ?_⟩
    · intro p n w member
      rw [empty] at member
      exact (List.not_mem_nil member).elim
    · split <;> simp [aligned]
  by_cases absent : rawResult s g = 0
  · have b_step : Step base a (selected base s t g) (site base 13, []) := by
      refine retireAt 13 image live rfl (noAccess a _ rfl stackAlign) ?_ rfl
      change (program base).evalInst instructions[13]! a = _
      rw [branchAbsent]
      change a.setPC (if rawResult s g = 0 then site base 13 + 24#64 else site base 13 + 4#64) = _
      have jump : site base 13 + 24#64 = site base 19 := by
        unfold site
        rw [BitVec.add_assoc]
        rfl
      rw [if_pos absent, jump]
      simp only [selected, a, absent]
      rfl
    simpa only [if_pos absent, List.append_nil] using
      (Retires.next a_step (.next b_step (.done _)))
  · let b := a.setPC (site base 14)
    let c := (b.writeReg64 x9 (node s)).setPC (site base 15)
    let d := (c.writeReg64 x9 (node s + rawResult s g)).setPC (site base 16)
    let header := (leafMemory s g).read32 (resultAddr s g)
    let f := (d.writeReg64 x9 (header.zeroExtend 64)).setPC (site base 17)
    let h := (f.setPState (Slot.ARM64.compare32 (header.zeroExtend 64) 1)).setPC (site base 18)
    have b_step : Step base a b (site base 13, []) := by
      refine retireAt 13 image live rfl (noAccess a _ rfl stackAlign) ?_ rfl
      change (program base).evalInst instructions[13]! a = b
      rw [branchAbsent]
      change a.setPC (if rawResult s g = 0 then site base 13 + 24#64 else site base 13 + 4#64) = b
      rw [if_neg absent, nextSite]
    have c_step : Step base b c (site base 14, [(slot s 5, 8, false)]) := by
      have address : b.sp + 40#64 = slot s 5 := by change t.sp + 40#64 = _; rw [sp]; rfl
      have grant : b.mem.canRead (b.sp + 40#64) 8 = true := by
        rw [address]
        exact readSlot 5
      refine retireAt 14 image live rfl ?_ ?_ ?_
      · refine ⟨?_, fun _ => stackAlign⟩
        intro p n w member
        change (p,n,w) ∈ [(b.sp + 40#64, 8, false)] at member
        simp only [List.mem_singleton, Prod.mk.injEq] at member
        rcases member with ⟨rfl,rfl,rfl⟩
        exact grant
      · change (program base).evalInst instructions[14]! b = c
        rw [loadNode base b stackAlign grant]
        change (b.writeReg64 x9 (t.mem.read64 (b.sp + 40#64))).setPC (site base 14 + 4#64) = c
        rw [address, mem, cached s g 5 (by decide), nextSite]
        rfl
      · change (site base 14, [(b.sp + 40#64, 8, false)]) = _
        rw [address]
    have d_step : Step base c d (site base 15, []) := by
      refine retireAt 15 image live rfl (noAccess c _ rfl stackAlign) ?_ rfl
      change (program base).evalInst instructions[15]! c = d
      rw [addOffset]
      change (c.writeReg64 x9 (node s + rawResult s g)).setPC (site base 15 + 4#64) = d
      rw [nextSite]
    have f_step : Step base d f (site base 16, [(resultAddr s g, 4, false)]) := by
      have grant : d.mem.canRead (d.readReg64 x9 + 4#64) 4 = true :=
        mem ▸ gate_readable e absent
      refine retireAt 16 image live rfl ?_ ?_ rfl
      · refine ⟨?_, fun _ => stackAlign⟩
        intro p n w member
        change (p,n,w) ∈ [(resultAddr s g, 4, false)] at member
        simp only [List.mem_singleton, Prod.mk.injEq] at member
        rcases member with ⟨rfl,rfl,rfl⟩
        exact grant
      · change (program base).evalInst instructions[16]! d = f
        rw [loadConnected base d grant]
        change (d.writeReg64 x9 ((t.mem.read32 (resultAddr s g)).zeroExtend 64)).setPC
          (site base 16 + 4#64) = f
        rw [mem, nextSite]
    have h_step : Step base f h (site base 17, []) := by
      refine retireAt 17 image live rfl (noAccess f _ rfl stackAlign) ?_ rfl
      change (program base).evalInst instructions[17]! f = h
      rw [compareConnected]
      change (f.setPState (Slot.ARM64.compare32 (header.zeroExtend 64) 1)).setPC
        (site base 17 + 4#64) = h
      rw [nextSite]
    have final_step : Step base h (selected base s t g) (site base 18, []) := by
      refine retireAt 18 image live rfl (noAccess h _ rfl stackAlign) ?_ rfl
      change (program base).evalInst instructions[18]! h = _
      rw [selectConnected]
      change (h.writeReg64 .x0 (if (Slot.ARM64.compare32 (header.zeroExtend 64) 1).z
        then rawResult s g else 0)).setPC (site base 18 + 4#64) = _
      have flag : (Slot.ARM64.compare32 (header.zeroExtend 64) 1).z = (header == connected) := by
        rw [Slot.ARM64.compare32_zero]
        unfold Slot.low32 connected
        have roundTrip : ((header.zeroExtend 64).setWidth 32) = header := by
          exact BitVec.setWidth_setWidth_of_le _ (by decide)
        rw [roundTrip]
        change (header.setWidth 64 == (1#32).setWidth 64) = (header == 1#32)
        by_cases equal : header = 1#32
        · simp only [equal, beq_self_eq_true]
        · have wide : header.setWidth 64 ≠ (1#32).setWidth 64 := by
            intro h
            apply equal
            have same := congrArg (BitVec.setWidth 32) h
            simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
              BitVec.setWidth_eq] using same
          simp only [beq_eq_false_iff_ne.mpr wide, beq_eq_false_iff_ne.mpr equal]
      rw [flag]
      simp only [beq_iff_eq, selected, if_neg absent, nextSite]
      have result_eq : (if header = connected then rawResult s g else 0) = result s g :=
        gated_result e absent
      rw [result_eq]
      rfl
    simpa only [if_neg absent] using
      (Retires.next a_step (.next b_step (.next c_step (.next d_step (.next f_step
        (.next h_step (.next final_step (.done _))))))))

end Libp2p.Peer.ARM64
