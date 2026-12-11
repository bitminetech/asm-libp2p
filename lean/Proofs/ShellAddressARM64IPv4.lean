import Proofs.ShellAddressARM64Validate

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr observe accessGranted move64)
open ShellRoom.ARM64 (read_write_gpr read_advance read_setPC)
set_option linter.unusedSimpArgs false

theorem prepareIPv4 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 21))
    (low : Addr) (lowReg : a.readReg64 x11 = low) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 x9 = 4 ∧ t.readReg64 x11 = low ∧ t.readReg64 x12 = 0 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 25) ∧ Traverses layout base s [21,22,23] a t := by
  let b := (a.writeReg64 x12 0).advancePC
  let c := (b.writeReg64 x9 4).advancePC
  let t := c.setPC (c.pc + 8)
  have hb : Stable s b := (h.writeReg 12 _ (by decide)).advance
  have hc : Stable s c := (hb.writeReg 9 _ (by decide)).advance
  have pcb : b.pc = _ := nextPC base a 21 pc
  have pcc : c.pc = base + BitVec.ofNat 64 (4 * 23) := nextPC base b 22 pcb
  have stepA : Site layout base s a b 21 := by
    apply onSite e h 21 pc
    · rfl
    · exact move64 _ _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pc
  have stepB : Site layout base s b c 22 := by
    apply onSite e hb 22 pcb
    · rfl
    · exact move64 _ _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pcb
  have stepC : Site layout base s c t 23 := by
    apply onSite e hc 23 pcc
    · rfl
    · exact branchAlways _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pcc
  refine ⟨t, hc.jump _, mem, ?_, ?_, ?_, ?_, ?_, .cons stepA (.cons stepB (.cons stepC (.nil _ _ _ _)))⟩
  · simpa [t, c, b, x9, x12, Reg.x0, read_setPC, read_advance, read_write_gpr] using src
  · simp [t, c, x9, read_setPC, read_advance, read_write_gpr]
  · simpa [t, c, b, x9, x11, x12, read_setPC, read_advance, read_write_gpr] using lowReg
  · simp [t, c, b, x9, x12, read_setPC, read_advance, read_write_gpr]
  · change c.pc + 8 = _
    rw [pcc, BitVec.add_assoc]
    rfl

theorem readIPv4 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0) (extent : (value s).extent = 16)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 20)) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 x9 = 4 ∧ t.readReg64 x11 = (value s).ipv4.setWidth 64 ∧ t.readReg64 x12 = 0 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 25) ∧ Traverses layout base s [20,21,22,23] a t := by
  let b := (a.writeReg64 x11 ((value s).ipv4.setWidth 64)).advancePC
  have hb : Stable s b := (h.writeReg 11 _ (by decide)).advance
  have pcb : b.pc = _ := nextPC base a 20 pc
  have grant : a.mem.canRead (a.readReg64 .x0 + 4) 4 = true := by
    rw [src]
    exact h.readGrant e 4 4 (by change 8 ≤ (value s).extent.toNat; rw [extent]; decide)
  have step : Site layout base s a b 20 := by
    apply onSite e h 20 pc
    · change accessGranted a (.ldr .W32 .W32 false x11 (.Offset .x0 4))
      simpa [accessGranted, observe, evalAddrMode] using grant
    · simpa [b, value, src, mem] using read32 (program layout base) a .x0 x11 4 (by decide) grant
    · change observe a (.ldr .W32 .W32 false x11 (.Offset .x0 4)) = _
      simp [observe, eventAt, evalAddrMode, src, pc] <;> rfl
  have srcB : b.readReg64 .x0 = s.readReg64 .x0 := by
    simpa [b, x11, Reg.x0, read_advance, read_write_gpr] using src
  have lowB : b.readReg64 x11 = (value s).ipv4.setWidth 64 := by
    simp [b, x11, read_advance, read_write_gpr]
  obtain ⟨t, ht, mt, st, ft, lt, pt, ct, tt⟩ := prepareIPv4 e hb mem srcB pcb _ lowB
  exact ⟨t, ht, mt, st, ft, lt, pt, ct, .cons step tt⟩

end Libp2p.ShellAddress.ARM64
