import Proofs.ShellAddressARM64IPv4

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr observe accessGranted loadPair move64)
open ShellRoom.ARM64 (read_write_gpr read_advance read_setPC read_flags)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem prepareIPv6 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 24))
    (low high : Addr) (l : a.readReg64 x11 = low) (r : a.readReg64 x12 = high) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 x9 = 6 ∧ t.readReg64 x11 = low ∧ t.readReg64 x12 = high ∧
      t.pc = base + BitVec.ofNat 64 (4 * 25) ∧ Traverses layout base s [24] a t := by
  let t := (a.writeReg64 x9 6).advancePC
  have step : Site layout base s a t 24 := by
    apply onSite e h 24 pc
    · rfl
    · exact move64 _ _ _ _
    · exact congrArg (fun p : Addr => (p, [])) pc
  refine ⟨t, (h.writeReg 9 _ (by decide)).advance, mem, ?_, ?_, ?_, ?_, nextPC base a 24 pc,
    .cons step (.nil _ _ _ _)⟩
  · simpa [t, x9, Reg.x0, read_advance, read_write_gpr] using src
  · simp [t, x9, read_advance, read_write_gpr]
  · simpa [t, x9, x11, read_advance, read_write_gpr] using l
  · simpa [t, x9, x12, read_advance, read_write_gpr] using r

def ipv6Path (v : NativeValue) : List Nat :=
  if v.low != 0 then [9,10,24]
  else if isMapped v then [9,10,11,12,13,14,15,21,22,23] else [9,10,11,12,13,24]

theorem readIPv6 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0) (extent : (value s).extent = 28)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 9)) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 x9 = (ipv6Address (value s)).family ∧
      t.readReg64 x11 = (ipv6Address (value s)).lowIP ∧ t.readReg64 x12 = (ipv6Address (value s)).highIP ∧
      t.pc = base + BitVec.ofNat 64 (4 * 25) ∧ Traverses layout base s (ipv6Path (value s)) a t := by
  let v := value s
  let b := ((a.writeReg64 x11 v.low).writeReg64 x12 v.high).advancePC
  have hb : Stable s b := ((h.writeReg 11 _ (by decide)).writeReg 12 _ (by decide)).advance
  have pcb : b.pc = base + BitVec.ofNat 64 (4 * 10) := nextPC base a 9 pc
  have lb : b.readReg64 x11 = v.low := by simp [b, x11, x12, read_advance, read_write_gpr]
  have rb : b.readReg64 x12 = v.high := by simp [b, x12, read_advance, read_write_gpr]
  have sb : b.readReg64 .x0 = s.readReg64 .x0 := by
    simpa [b, x11, x12, Reg.x0, read_advance, read_write_gpr] using src
  have fit : 24 ≤ nativeExtent s := by change 24 ≤ v.extent.toNat; rw [extent]; decide
  have g1 : a.mem.canRead (a.readReg64 .x0 + 8) 8 = true := by
    rw [src]; exact h.readGrant e 8 8 (by omega)
  have g2 : a.mem.canRead (a.readReg64 .x0 + 8 + 8) 8 = true := by
    rw [src, BitVec.add_assoc]; exact h.readGrant e 16 8 fit
  have stepA : Site layout base s a b 9 := by
    apply onSite e h 9 pc
    · change accessGranted a (.ldp .W64 false x11 x12 (.Offset .x0 8))
      simpa [accessGranted, observe, evalAddrMode] using And.intro g1 g2
    · simpa [b, v, value, src, mem, BitVec.add_assoc] using loadPair (program layout base) a x11 x12 8 g1 g2
    · change observe a (.ldp .W64 false x11 x12 (.Offset .x0 8)) = _
      simp [observe, eventAt, evalAddrMode, src, pc, BitVec.add_assoc] <;> rfl
  by_cases nz : v.low = 0
  · let c := b.advancePC
    have hc := hb.advance
    have pcc : c.pc = _ := nextPC base b 10 pcb
    have stepB : Site layout base s b c 10 := by
      apply onSite e hb 10 pcb
      · rfl
      · change (program layout base).evalInst (.cbz .W64 true x11 56) b = c
        rw [branchNonzero, lb, nz]
        rfl
      · exact congrArg (fun p : Addr => (p, [])) pcb
    let d := (c.writeReg64 x13 0xffff0000).advancePC
    let f := (d.setPState (compare32 (v.high.setWidth 32) 0xffff0000)).advancePC
    have hd : Stable s d := (hc.writeReg 13 _ (by decide)).advance
    have hf : Stable s f := (hd.flags _).advance
    have pcd : d.pc = _ := nextPC base c 11 pcc
    have pcf : f.pc = base + BitVec.ofNat 64 (4 * 13) := nextPC base d 12 pcd
    have lf : f.readReg64 x11 = v.low := by
      simpa [f, d, c, x11, x13, read_advance, read_flags, read_write_gpr] using lb
    have rf : f.readReg64 x12 = v.high := by
      simpa [f, d, c, x12, x13, read_advance, read_flags, read_write_gpr] using rb
    have sf : f.readReg64 .x0 = s.readReg64 .x0 := by
      simpa [f, d, c, x13, Reg.x0, read_advance, read_flags, read_write_gpr] using sb
    have stepC : Site layout base s c d 11 := by
      apply onSite e hc 11 pcc
      · rfl
      · exact marker _ _
      · exact congrArg (fun p : Addr => (p, [])) pcc
    have stepD : Site layout base s d f 12 := by
      apply onSite e hd 12 pcd
      · rfl
      · change (program layout base).evalInst (.addSubShift .W32 .SUBS .xzr x12 x13 .LSL 0) d = f
        rw [cmpRegister]
        have rb' : b.readReg64 (.gpr 12) = v.high := rb
        simp only [f, d, c, x12, x13, read_advance, read_write_gpr, reduceCtorEq, decide_false, Bool.false_and, if_false, if_true]
        rw [rb']
        simp
      · exact congrArg (fun p : Addr => (p, [])) pcd
    by_cases mark : v.high.setWidth 32 = 0xffff0000
    · let g := f.advancePC
      have hg := hf.advance
      have pcg : g.pc = _ := nextPC base f 13 pcf
      have stepF : Site layout base s f g 13 := by
        apply onSite e hf 13 pcf
        · rfl
        · change (program layout base).evalInst (.bCond .NE 44) f = g
          rw [branchNe, show f.pstate = compare32 (v.high.setWidth 32) 0xffff0000 from rfl, compare32_zero, mark]
          rfl
        · exact congrArg (fun p : Addr => (p, [])) pcf
      let j := (g.writeReg64 x11 (v.high >>> (32 : Nat))).advancePC
      let k := j.setPC (j.pc + 24)
      have hj : Stable s j := (hg.writeReg 11 _ (by decide)).advance
      have hk := hj.jump (j.pc + 24)
      have pcj : j.pc = base + BitVec.ofNat 64 (4 * 15) := nextPC base g 14 pcg
      have pck : k.pc = base + BitVec.ofNat 64 (4 * 21) := by
        change j.pc + 24 = _
        rw [pcj, BitVec.add_assoc]
        rfl
      have stepG : Site layout base s g j 14 := by
        apply onSite e hg 14 pcg
        · rfl
        · change (program layout base).evalInst (.bitfield .W64 .UBFM x11 x12 32 63) g = j
          rw [lsr32, show g.readReg64 x12 = v.high from rf]
        · exact congrArg (fun p : Addr => (p, [])) pcg
      have stepJ : Site layout base s j k 15 := by
        apply onSite e hj 15 pcj
        · rfl
        · exact branchAlways _ _ _
        · exact congrArg (fun p : Addr => (p, [])) pcj
      have sk : k.readReg64 .x0 = s.readReg64 .x0 := by
        simpa [k, j, g, x11, Reg.x0, read_advance, read_setPC, read_write_gpr] using sf
      have lk : k.readReg64 x11 = v.high >>> (32 : Nat) := by
        simp [k, j, x11, read_advance, read_setPC, read_write_gpr]
      obtain ⟨t, ht, mt, st, ft, lt, rt, pct, run⟩ := prepareIPv4 e hk mem sk pck _ lk
      have mapped : isMapped v = true := by simp [isMapped, nz, mark]
      refine ⟨t, ht, mt, st, ?_, ?_, ?_, pct, ?_⟩
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address] using ft
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address, mappedWord] using lt
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address] using rt
      · change Traverses layout base s (ipv6Path v) a t
        simp only [ipv6Path, nz, mapped, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
        exact .cons stepA (.cons stepB (.cons stepC (.cons stepD (.cons stepF (.cons stepG (.cons stepJ run))))))
    · let g := f.setPC (f.pc + 44)
      have hg := hf.jump (f.pc + 44)
      have pcg : g.pc = base + BitVec.ofNat 64 (4 * 24) := by
        change f.pc + 44 = _
        rw [pcf, BitVec.add_assoc]
        rfl
      have stepF : Site layout base s f g 13 := by
        apply onSite e hf 13 pcf
        · rfl
        · change (program layout base).evalInst (.bCond .NE 44) f = g
          rw [branchNe, show f.pstate = compare32 (v.high.setWidth 32) 0xffff0000 from rfl, compare32_zero,
            show (v.high.setWidth 32 == 0xffff0000) = false from by simpa using mark]
          rfl
        · exact congrArg (fun p : Addr => (p, [])) pcf
      obtain ⟨t, ht, mt, st, ft, lt, rt, pct, run⟩ := prepareIPv6 e hg mem sf pcg v.low v.high lf rf
      have mapped : isMapped v = false := by
        unfold isMapped
        rw [show (v.high.setWidth 32 == 0xffff0000) = false from by simpa using mark]
        exact Bool.and_false _
      refine ⟨t, ht, mt, st, ?_, ?_, ?_, pct, ?_⟩
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using ft
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using lt
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using rt
      · change Traverses layout base s (ipv6Path v) a t
        simp only [ipv6Path, nz, mapped, bne_self_eq_false, Bool.false_eq_true, if_false]
        exact .cons stepA (.cons stepB (.cons stepC (.cons stepD (.cons stepF run))))
  · let c := b.setPC (b.pc + 56)
    have hc := hb.jump (b.pc + 56)
    have pcc : c.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change b.pc + 56 = _
      rw [pcb, BitVec.add_assoc]
      rfl
    have stepB : Site layout base s b c 10 := by
      apply onSite e hb 10 pcb
      · rfl
      · change (program layout base).evalInst (.cbz .W64 true x11 56) b = c
        rw [branchNonzero, lb]
        rw [show (v.low != 0) = true from by simpa using nz]
        rfl
      · exact congrArg (fun p : Addr => (p, [])) pcb
    obtain ⟨t, ht, mt, st, ft, lt, rt, pct, run⟩ := prepareIPv6 e hc mem sb pcc v.low v.high lb rb
    have mapped : isMapped v = false := by
      unfold isMapped
      rw [show (v.low == 0) = false from by simpa using nz]
      rfl
    refine ⟨t, ht, mt, st, ?_, ?_, ?_, pct, ?_⟩
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using ft
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using lt
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using rt
    · change Traverses layout base s (ipv6Path v) a t
      simp only [ipv6Path, bne_iff_ne, if_pos nz]
      exact .cons stepA (.cons stepB run)

end Libp2p.ShellAddress.ARM64
