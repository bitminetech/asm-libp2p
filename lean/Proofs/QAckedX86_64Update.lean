import Proofs.QAckedX86_64Gate

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (testRax)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3300000

omit placement in
private theorem full_mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

omit placement in
private theorem add_address (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩ s =
      ((s.setFlags (Flags.add .q s.regs.rax s.regs.r12 s.flags)).setReg .q .rax
        (s.regs.rax + s.regs.r12)).setRip (s.rip + 3#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask, Regs.get, Regs.set, full_mask,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.addResult, Value.writeView]

omit placement in
private theorem result_slot (q : QStreamOf.Lookup) (present : q.result ≠ 0) : q.result = q.slot := by
  obtain ⟨key, index, live, same⟩ := q.result_eq_offset.mp present
  simp only [QStreamOf.Lookup.result, key, index, live, same, if_true, if_pos live]

def addressed (base : Val) (s t : Cpu) (q : QStreamOf.Lookup) : Cpu :=
  let a := updatedEntry base q t
  (((a.setFlags (Flags.add .q a.regs.rax a.regs.r12 a.flags)).setReg .q .rax (field s q.slot))).setRip (site base 19)

def loadedFlight (base : Val) (s t : Cpu) (q : QStreamOf.Lookup) : Cpu :=
  let b := addressed base s t q
  (b.setReg .q .rcx (s.mem.readSize .q (flight s q))).setRip (site base 20)

def loadedCount (base : Val) (s t : Cpu) (q : QStreamOf.Lookup) : Cpu :=
  let c := loadedFlight base s t q
  (c.setReg .q .rdx (count s)).setRip (site base 21)

def updateBody (base : Val) (s t : Cpu) (q : QStreamOf.Lookup) : Cpu :=
  if q.result = 0 then updatedEntry base q t else
    let w := subtracted (loadedCount base s t q)
    ({w with mem := w.mem.writeSize .q (flight s q) (remainingWord (s.mem.readSize .q (flight s q)) (count s))} : Cpu).setRip (site base 25)

omit placement in
private theorem next_pc (base : Val) (i n : Nat) (hi : offsets[i]! + n = offsets[i+1]!) :
    site base i + BitVec.ofNat 64 n = site base (i+1) := by
  rw [site, site, BitVec.add_assoc, ← BitVec.ofNat_add, hi]

private theorem unchanged_count {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    (e : Entry base s q) : (lookupMemory base s q).readSize .q (ack s + 8#64) = count s :=
  Agree.readWord (fun a ha => lookup_agree base s q e.ackFrame a (subspan (extent := ackBytes) (offset := 8) (size := 8) (by decide) ha))

theorem present_steps {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : UpdateInput base s t q) (present : q.result ≠ 0) :
    Retires base [
      (site base 18, []), (site base 19, [(false, flight s q, 8)]),
      (site base 20, [(false, ack s + 8#64, 8)]), (site base 21, []),
      (site base 22, []), (site base 23, []), (site base 24, [(true, flight s q, 8)])]
      (updatedEntry base q t) (updateBody base s t q) := by
  let a := updatedEntry base q t
  let b := addressed base s t q
  let c := loadedFlight base s t q
  let d := loadedCount base s t q
  let u := compared d
  let v := selected d
  let w := subtracted d
  have image : HasImage base t.mem := h.mem.symm ▸ lookup_loaded e
  have apc : a.rip = site base 18 := by simp [a, updatedEntry, present, Cpu.setRip]
  have addr₁ : a.regs.rax + a.regs.r12 = field s q.slot := by
    simp [a, updatedEntry, testRax, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.set,
      Value.writeView, Value.trunc, Size.mask, full_mask, h.r12, field,
      result_slot q present, BitVec.add_comm]
  have addr₂ : b.regs.rax + 360#64 = flight s q := by
    simp [b, addressed, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView,
      Value.trunc, Size.mask, full_mask, flight, field, flightField, BitVec.ofNat_add, BitVec.add_assoc]
  have flying : t.mem.readSize .q (flight s q) = s.mem.readSize .q (flight s q) := by
    rw [h.mem]
    exact Agree.readWord (fun a ha => lookup_agree base s q e.stateFrame a (subspan (flight_fits q present).1 ha))
  have ackAddr : c.regs.rbx + 8#64 = ack s + 8#64 := congrArg (· + 8#64) h.rbx
  have counted : t.mem.readSize .q (ack s + 8#64) = count s := h.mem ▸ unchanged_count e
  have first : Retires base [(site base 18, [])] a b := by
    apply one 18 (s := a) h.live apc image
    · refine (add_address a h.live).trans ?_
      rw [addr₁, apc, next_pc base 18 3 (by decide)]
      rfl
    · change (a.rip, []) = _
      rw [apc]
  have second : Retires base [(site base 19, [(false, flight s q, 8)])] b c := by
    apply one 19 (s := b) h.live rfl image
    · refine (load_word b h.live .rcx .rax 360 7).trans ?_
      change (b.setReg .q .rcx (t.mem.readSize .q (b.regs.rax + 360#64))).setRip
        (site base 19 + 7#64) = c
      rw [addr₂, flying, next_pc base 19 7 (by decide)]
      rfl
    · change QStreamOf.X86_64.observation b
        ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 360}), 7⟩ = _
      simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, addr₂]
      rfl
  have third : Retires base [(site base 20, [(false, ack s + 8#64, 8)])] c d := by
    apply one 20 (s := c) h.live rfl image
    · refine (load_word c h.live .rdx .rbx 8 4).trans ?_
      change (c.setReg .q .rdx (t.mem.readSize .q (c.regs.rbx + 8#64))).setRip
        (site base 20 + 4#64) = d
      rw [ackAddr, counted, next_pc base 20 4 (by decide)]
      rfl
    · change QStreamOf.X86_64.observation c
        ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 8}), 4⟩ = _
      simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, ackAddr]
      rfl
  have upc : u.rip = site base 22 := by
    rw [show u = compared d by rfl, compared_effect d h.live]
    exact next_pc base 21 3 (by decide)
  have ulive : u.ms = none := by
    rw [show u = compared d by rfl, compared_effect d h.live]
    exact h.live
  have umem : u.mem = t.mem := by
    rw [show u = compared d by rfl, compared_effect d h.live]
    rfl
  have vpc : v.rip = site base 23 := by
    rw [show v = selected d by rfl, selected_effect d h.live]
    change u.rip + 4#64 = _
    rw [upc]
    exact next_pc base 22 4 (by decide)
  have vlive : v.ms = none := by
    rw [show v = selected d by rfl, selected_effect d h.live]
    exact ulive
  have vmem : v.mem = t.mem := by
    rw [show v = selected d by rfl, selected_effect d h.live]
    exact umem
  have wpc : w.rip = site base 24 := by
    rw [show w = subtracted d by rfl, subtracted_effect d h.live]
    change v.rip + 3#64 = _
    rw [vpc]
    exact next_pc base 23 3 (by decide)
  have wlive : w.ms = none := by
    rw [show w = subtracted d by rfl, subtracted_effect d h.live]
    exact vlive
  have wmem : w.mem = t.mem := by
    rw [show w = subtracted d by rfl, subtracted_effect d h.live]
    exact vmem
  have waddr : w.regs.rax + 360#64 = flight s q := by
    rw [show w = subtracted d by rfl, subtracted_effect d h.live, selected_effect d h.live,
      compared_effect d h.live]
    exact addr₂
  have wvalue : w.regs.rcx = remainingWord (s.mem.readSize .q (flight s q)) (count s) := by
    rw [show w = subtracted d by rfl, subtracted_value d h.live]
    simp [d, c, loadedCount, loadedFlight, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Value.trunc, Size.mask, full_mask]
  have fourth : Retires base [(site base 21, [])] d u := by
    exact one 21 h.live rfl image rfl rfl
  have fifth : Retires base [(site base 22, [])] u v := by
    apply one 22 ulive upc (umem.symm ▸ image) rfl
    change (u.rip, []) = _
    rw [upc]
  have sixth : Retires base [(site base 23, [])] v w := by
    apply one 23 vlive vpc (vmem.symm ▸ image) rfl
    change (v.rip, []) = _
    rw [vpc]
  have seventh : Retires base [(site base 24, [(true, flight s q, 8)])] w (updateBody base s t q) := by
    apply one 24 wlive wpc (wmem.symm ▸ image)
    · refine (store_word w wlive .rax .rcx 360 7).trans ?_
      change ({w with mem := w.mem.writeSize .q (w.regs.rax + 360#64) w.regs.rcx} : Cpu).setRip
        (w.rip + 7#64) = _
      rw [waddr, wvalue, wpc, next_pc base 24 7 (by decide), updateBody, if_neg present]
      rfl
    · change QStreamOf.X86_64.observation w
        ⟨.mov .q (.mem {base := some .rax, disp := 360}) (.reg .rcx), 7⟩ = _
      simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, waddr, wpc]
  exact first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))

end Libp2p.QAcked.X86_64
