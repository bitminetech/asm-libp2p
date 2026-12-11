import Proofs.ShellAddressARM64Validate

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout AddressValue)
open ShellSockaddr.ARM64 (Addr Frame observe accessGranted move64 returnLink swapPort)
open ShellRoom.ARM64 (read_write_gpr read_advance read_setPC read_setMem)
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem storeOutput (p : Program) (s : State) (r q : Reg) (off : Addr)
    (first : s.mem.canWrite (s.readReg64 .x2 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r q (.Offset .x2 off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x2 + off) (s.readReg64 r)).write64
        (s.readReg64 .x2 + off + 8) (s.readReg64 q))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x2 + off) 8 && s.mem.canWrite (s.readReg64 .x2 + off + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

theorem finishFailure {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 31)) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = 2 ∧
      t.pc = s.readReg64 .lr ∧ Traverses layout base s [31,32] a t := by
  let b := (a.writeReg64 .x0 2).advancePC
  let t := b.setPC (b.readReg64 .lr)
  have hb : Stable s b := (h.writeReg 0 _ (by decide)).advance
  have pcb : b.pc = _ := nextPC base a 31 pc
  have stepA : Site layout base s a b 31 := by
    apply onSite e h 31 pc
    · rfl
    · exact move64 _ _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pc
  have stepB : Site layout base s b t 32 := by
    apply onSite e hb 32 pcb
    · rfl
    · exact returnLink _ _
    · exact congrArg (fun p : Addr => (p, [])) pcb
  refine ⟨t, hb.jump _, mem, ?_, hb.link, .cons stepA (.cons stepB (.nil _ _ _ _))⟩
  simp [t, b, Reg.x0, read_setPC, read_advance, read_write_gpr]

theorem finishSuccess {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0) (bound : 4 ≤ nativeExtent s)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 25))
    (family low high : Addr)
    (familyReg : a.readReg64 x9 = family) (lowReg : a.readReg64 x11 = low)
    (highReg : a.readReg64 x12 = high) :
    ∃ t, Stable s t ∧ t.mem = encode s.mem (s.readReg64 .x2) ⟨family, portablePort (value s).port, low, high⟩ ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧
      Traverses layout base s [25,26,27,28,29,30] a t := by
  let raw := (value s).port
  let port := portablePort raw
  let b := (a.writeReg64 x10 (raw.setWidth 64)).advancePC
  let c := (b.writeReg64 x10 port).advancePC
  let out := s.readReg64 .x2
  let d := (c.setMem ((c.mem.write64 out family).write64 (out + 8) port)).advancePC
  let f := (d.setMem ((d.mem.write64 (out + 16) low).write64 (out + 24) high)).advancePC
  let g := (f.writeReg64 .x0 0).advancePC
  let t := g.setPC (g.readReg64 .lr)
  have hb : Stable s b := (h.writeReg 10 _ (by decide)).advance
  have hc : Stable s c := (hb.writeReg 10 _ (by decide)).advance
  have write0 : Frame c.mem (c.mem.write64 out family) (OutputBytes s) := by
    have q := writeOwned (s := s) (t := c) 0 family (by decide)
    change Frame c.mem (c.mem.write64 (out + 0#64) family) (OutputBytes s) at q
    rw [BitVec.add_zero] at q
    exact q
  have write1 : Frame (c.mem.write64 out family) ((c.mem.write64 out family).write64 (out + 8) port)
      (OutputBytes s) :=
    writeOwned (s := s) (t := c.setMem (c.mem.write64 out family)) 8 port (by decide)
  have hd : Stable s d := (hc.store _ (write0.trans write1)).advance
  have write2 : Frame d.mem (d.mem.write64 (out + 16) low) (OutputBytes s) :=
    writeOwned (s := s) (t := d) 16 low (by decide)
  have write3 : Frame (d.mem.write64 (out + 16) low)
      ((d.mem.write64 (out + 16) low).write64 (out + 24) high) (OutputBytes s) :=
    writeOwned (s := s) (t := d.setMem (d.mem.write64 (out + 16) low)) 24 high (by decide)
  have hf : Stable s f := (hd.store _ (write2.trans write3)).advance
  have hg : Stable s g := (hf.writeReg 0 _ (by decide)).advance
  have pcb : b.pc = _ := nextPC base a 25 pc
  have pcc : c.pc = _ := nextPC base b 26 pcb
  have pcd : d.pc = _ := nextPC base c 27 pcc
  have pcf : f.pc = _ := nextPC base d 28 pcd
  have pcg : g.pc = _ := nextPC base f 29 pcf
  have portGrant : a.mem.canRead (a.readReg64 .x0 + 2) 2 = true := by
    rw [src]; exact h.readGrant e 2 2 bound
  have stepA : Site layout base s a b 25 := by
    apply onSite e h 25 pc
    · change accessGranted a (.ldr .W32 .H16 false x10 (.Offset .x0 2))
      simpa [accessGranted, observe, evalAddrMode] using portGrant
    · simpa [b, raw, value, src, mem] using read16 (program layout base) a .x0 x10 2 (by decide) portGrant
    · change observe a (.ldr .W32 .H16 false x10 (.Offset .x0 2)) = _
      simp [observe, eventAt, evalAddrMode, src, pc] <;> rfl
  have stepB : Site layout base s b c 26 := by
    apply onSite e hb 26 pcb
    · rfl
    · simpa [c, b, x10, read_advance, read_write_gpr, port_exact, port] using swapPort (program layout base) b
    · exact congrArg (fun p : Addr => (p, [])) pcb
  have stepC : Site layout base s c d 27 := by
    have first : c.mem.canWrite (c.readReg64 .x2 + 0) 8 = true := by
      rw [hc.output]; exact hc.writeGrant e 0 8 (by decide)
    have second : c.mem.canWrite (c.readReg64 .x2 + 0 + 8) 8 = true := by
      change c.mem.canWrite (c.readReg64 .x2 + 0#64 + 8) 8 = true
      rw [hc.output, BitVec.add_zero]; exact hc.writeGrant e 8 8 (by decide)
    apply onSite e hc 27 pcc
    · change accessGranted c (.stp .W64 x9 x10 (.Offset .x2 0))
      simpa [accessGranted, observe, evalAddrMode] using And.intro first second
    · change (program layout base).evalInst (.stp .W64 x9 x10 (.Offset .x2 0)) c = d
      have cr : c.readReg64 x9 = family := by simpa [c, b, x9, x10, read_advance, read_write_gpr] using familyReg
      have cp : c.readReg64 x10 = port := by simp [c, x10, read_advance, read_write_gpr]
      rw [storeOutput _ _ _ _ _ first second, hc.output, cr, cp]
      change (c.setMem ((c.mem.write64 (out + 0#64) family).write64 (out + 0#64 + 8) port)).advancePC = d
      rw [BitVec.add_zero]
    · change observe c (.stp .W64 x9 x10 (.Offset .x2 0)) = _
      simp [observe, eventAt, evalAddrMode, hc.output, pcc] <;> rfl
  have stepD : Site layout base s d f 28 := by
    have first : d.mem.canWrite (d.readReg64 .x2 + 16) 8 = true := by
      rw [hd.output]; exact hd.writeGrant e 16 8 (by decide)
    have second : d.mem.canWrite (d.readReg64 .x2 + 16 + 8) 8 = true := by
      rw [hd.output, BitVec.add_assoc]; exact hd.writeGrant e 24 8 (by decide)
    apply onSite e hd 28 pcd
    · change accessGranted d (.stp .W64 x11 x12 (.Offset .x2 16))
      simpa [accessGranted, observe, evalAddrMode] using And.intro first second
    · change (program layout base).evalInst (.stp .W64 x11 x12 (.Offset .x2 16)) d = f
      have dl : d.readReg64 x11 = low := by simpa [d, c, b, x10, x11, read_advance, read_setMem, read_write_gpr] using lowReg
      have dh : d.readReg64 x12 = high := by simpa [d, c, b, x10, x12, read_advance, read_setMem, read_write_gpr] using highReg
      rw [storeOutput _ _ _ _ _ first second, hd.output, dl, dh, BitVec.add_assoc]
      rfl
    · change observe d (.stp .W64 x11 x12 (.Offset .x2 16)) = _
      simp [observe, eventAt, evalAddrMode, hd.output, pcd, BitVec.add_assoc] <;> rfl
  have stepF : Site layout base s f g 29 := by
    apply onSite e hf 29 pcf
    · rfl
    · exact move64 _ _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pcf
  have stepG : Site layout base s g t 30 := by
    apply onSite e hg 30 pcg
    · rfl
    · exact returnLink _ _
    · exact congrArg (fun p : Addr => (p, [])) pcg
  refine ⟨t, hg.jump _, ?_, ?_, hg.link,
    .cons stepA (.cons stepB (.cons stepC (.cons stepD (.cons stepF (.cons stepG (.nil _ _ _ _))))))⟩
  · have finalMemory : t.mem = encode a.mem out ⟨family, port, low, high⟩ := rfl
    rw [finalMemory, mem]
  · simp [t, g, Reg.x0, read_setPC, read_advance, read_write_gpr]

end Libp2p.ShellAddress.ARM64
