import Proofs.ShellAddressX86_64Finish
import Proofs.ShellAddressARM64Steps

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout)
open ShellSockaddr.X86_64 (load)
open ShellSize.X86_64 (mov_imm mov_reg zero_reg32 testZero test_zero condition_zero)
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

theorem prepareIPv4 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 21) (bits : Val) (low : a.regs.rcx = bits) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.rip = sitePC layout base 25 ∧
      t.regs.rax = 4 ∧ t.regs.rcx = bits ∧ t.regs.r8 = 0 ∧ Traverses layout base s [21,22,23] a t := by
  let b := ((a.undefBit.2.setFlags (Flags.logic .d 0 a.undefBit.1 a.flags)).setReg .d .r8 0).setRip
    (sitePC layout base 22)
  let c := (b.setReg .d .rax 4).setRip (sitePC layout base 23)
  let t := c.setRip (sitePC layout base 25)
  have hb : Stable s b := ((h.oracle.setFlags _).setReg .d .r8 _ (by simp)).movePC _
  have hc : Stable s c := (hb.setReg .d .rax _ (by simp)).movePC _
  have sa : Site layout base s a b 21 := by
    apply advanceAt e h 21 pc
    exact zero_reg32 _ _ _ h.running
  have sb : Site layout base s b c 22 := by
    apply advanceAt e hb 22 rfl
    exact mov_imm _ _ _ _ _ hb.running
  have sc : Site layout base s c t 23 := by
    apply jumpAt e hc 23 25 rfl 5 2 rfl
    cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
  exact ⟨t, hc.movePC _, mem, rfl, rfl, low, rfl, .cons sa (.cons sb (.cons sc (.nil _ _ _ _)))⟩

theorem readIPv4 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 20) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.rip = sitePC layout base 25 ∧
      t.regs.rax = 4 ∧ t.regs.rcx = (value s).ipv4.setWidth 64 ∧ t.regs.r8 = 0 ∧
      Traverses layout base s [20,21,22,23] a t := by
  let v := (value s).ipv4.setWidth 64
  let b := (a.setReg .d .rcx v).setRip (sitePC layout base 21)
  have hb : Stable s b := (h.setReg .d .rcx _ (by simp)).movePC _
  have sa : Site layout base s a b 20 := by
    apply advanceAt e h 20 pc
    change step ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi, disp := 4}),3⟩ a =
      (a.setReg .d .rcx v).setRip (a.rip + 3)
    rw [load _ _ _ _ _ _ h.running]
    simp [Regs.get, h.input, mem, Cpu.setReg, Regs.set, Value.writeView, v, value, dword,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have bv : b.regs.rcx = v := by
    change (a.setReg .d .rcx v).regs.get .rcx = v
    rw [regs_write, widened]
  obtain ⟨t, ht, mt, pct, f, l, r, run⟩ := prepareIPv4 e hb mem rfl v bv
  exact ⟨t, ht, mt, pct, f, l, r, .cons sa run⟩

theorem prepareIPv6 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 24) (low high : Val)
    (l : a.regs.rcx = low) (r : a.regs.r8 = high) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.rip = sitePC layout base 25 ∧
      t.regs.rax = 6 ∧ t.regs.rcx = low ∧ t.regs.r8 = high ∧ Traverses layout base s [24] a t := by
  let t := (a.setReg .d .rax 6).setRip (sitePC layout base 25)
  have sa : Site layout base s a t 24 := by
    apply advanceAt e h 24 pc
    exact mov_imm _ _ _ _ _ h.running
  exact ⟨t, (h.setReg .d .rax _ (by simp)).movePC _, mem, rfl, rfl, l, r, .cons sa (.nil _ _ _ _)⟩

theorem shiftMapped (a : Cpu) (live : a.ms = none) :
    let t := step ⟨.shift .shr .q (.reg .rcx) (.imm8 32),4⟩ a
    t.regs = a.regs.set .rcx (a.regs.rcx >>> (32 : Nat)) ∧ t.rip = a.rip + 4 ∧ t.mem = a.mem ∧
      t.ms = none ∧ VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient a ∧
      t.oracle.bits = a.oracle.bits := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Flags.shiftCount,
    Regs.get, Value.writeView, VarintLength.X86_64.ambient]

theorem shiftStable {s a : Cpu} (h : Stable s a) :
    Stable s (step ⟨.shift .shr .q (.reg .rcx) (.imm8 32),4⟩ a) := by
  obtain ⟨regs, _, mem, running, env, bits⟩ := shiftMapped a h.running
  refine ⟨?_, running, ?_, env.trans h.environment, bits.trans h.oracleBits⟩
  · intro p outside
    rw [mem]
    exact h.frame p outside
  · intro r kept
    rw [regs]
    have same := h.reg r kept
    cases r <;> simp [Regs.set, Regs.get] at kept same ⊢ <;> first | contradiction | exact same

def ipv6Path (v : NativeValue) : List Nat :=
  if v.low != 0 then [8,9,10,11,24]
  else if isMapped v then [8,9,10,11,12,13,14,15,16,21,22,23] else [8,9,10,11,12,13,24]


theorem readIPv6 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 8) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.rip = sitePC layout base 25 ∧
      t.regs.rax = (ipv6Address (value s)).family ∧
      t.regs.rcx = (ipv6Address (value s)).lowIP ∧ t.regs.r8 = (ipv6Address (value s)).highIP ∧
      Traverses layout base s (ipv6Path (value s)) a t := by
  let v := value s
  let b := (a.setReg .q .rcx v.low).setRip (sitePC layout base 9)
  let c := (b.setReg .q .r8 v.high).setRip (sitePC layout base 10)
  let d := testZero c .rcx 3
  have hb : Stable s b := (h.setReg .q .rcx _ (by simp)).movePC _
  have hc : Stable s c := (hb.setReg .q .r8 _ (by simp)).movePC _
  have hd : Stable s d := ((hc.oracle).setFlags _).movePC _
  have pcd : d.rip = sitePC layout base 11 := adjacent layout base 10
  have ld : d.regs.rcx = v.low := rfl
  have rd : d.regs.r8 = v.high := rfl
  have sa : Site layout base s a b 8 := by
    apply advanceAt e h 8 pc
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}),4⟩ a =
      (a.setReg .q .rcx v.low).setRip (a.rip + 4)
    rw [load _ _ _ _ _ _ h.running]
    simp [Regs.get, h.input, mem, v, value]
  have sb : Site layout base s b c 9 := by
    apply advanceAt e hb 9 rfl
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 16}),4⟩ b =
      (b.setReg .q .r8 v.high).setRip (b.rip + 4)
    rw [load _ _ _ _ _ _ hb.running]
    simp [Regs.get, hb.input, show b.mem = s.mem from mem, v, value]
  have sc : Site layout base s c d 10 := by
    apply onSite e hc 10 rfl
    exact test_zero _ _ _ hc.running
  have test : Cc.eval .ne d.flags = !(v.low == 0) := by
    rw [branchNE, condition_zero]
    rfl
  by_cases low : v.low = 0
  · let f := d.setRip (sitePC layout base 12)
    let g := compare32 f .r8 0xffff0000 7
    have hf := hd.movePC (sitePC layout base 12)
    have hg : Stable s g := (hf.setFlags _).movePC _
    have pcg : g.rip = sitePC layout base 13 := adjacent layout base 12
    have sd : Site layout base s d f 11 := by
      apply conditionAt e hd 11 12 pcd .ne (if isMac layout then 41 else 39) 2 false
      · cases layout <;> rfl
      · rw [test, low]; rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    have sf : Site layout base s f g 12 := by
      apply onSite e hf 12 rfl
      exact cmp32 _ _ _ _ hf.running
    have marker : Cc.eval .ne g.flags = !(v.high.setWidth 32 == 0xffff0000) := by
      rw [branchNE, cc32]
      rfl
    by_cases hit : v.high.setWidth 32 = 0xffff0000
    · let k := g.setRip (sitePC layout base 14)
      let j := (k.setReg .q .rcx v.high).setRip (sitePC layout base 15)
      let q := step ⟨.shift .shr .q (.reg .rcx) (.imm8 32),4⟩ j
      let r := q.setRip (sitePC layout base 21)
      have hk := hg.movePC (sitePC layout base 14)
      have hj : Stable s j := (hk.setReg .q .rcx _ (by simp)).movePC _
      have hq : Stable s q := shiftStable hj
      have hr := hq.movePC (sitePC layout base 21)
      obtain ⟨regs, pcq, mq, _, _, _⟩ := shiftMapped j hj.running
      have sg : Site layout base s g k 13 := by
        apply conditionAt e hg 13 14 pcg .ne (if isMac layout then 32 else 30) 2 false
        · cases layout <;> rfl
        · rw [marker, hit]; rfl
        · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
      have sk : Site layout base s k j 14 := by
        apply advanceAt e hk 14 rfl
        exact mov_reg _ _ _ _ hk.running
      have sj : Site layout base s j q 15 := by
        apply onSite e hj 15 rfl
        rfl
      have sq : Site layout base s q r 16 := by
        apply jumpAt e hq 16 21 (pcq.trans (adjacent layout base 15)) (if isMac layout then 13 else 11) 2
        · cases layout <;> rfl
        · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
      have result : r.regs.rcx = v.high >>> (32 : Nat) := by
        change q.regs.rcx = _
        change (step ⟨.shift .shr .q (.reg .rcx) (.imm8 32),4⟩ j).regs.rcx = _
        rw [regs]
        rfl
      obtain ⟨t, ht, mt, pt, ft, lt, rt, run⟩ := prepareIPv4 e hr (mq.trans mem) rfl _ result
      have mapped : isMapped v = true := by simp [isMapped, low, hit]
      refine ⟨t, ht, mt, pt, ?_, ?_, ?_, ?_⟩
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address] using ft
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address, ARM64.mappedWord] using lt
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, if_true, ipv4Address] using rt
      · change Traverses layout base s (ipv6Path v) a t
        simp only [ipv6Path, low, mapped, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
        exact .cons sa (.cons sb (.cons sc (.cons sd (.cons sf (.cons sg (.cons sk (.cons sj (.cons sq run))))))))
    · let k := g.setRip (sitePC layout base 24)
      have hk := hg.movePC (sitePC layout base 24)
      have sg : Site layout base s g k 13 := by
        apply conditionAt e hg 13 24 pcg .ne (if isMac layout then 32 else 30) 2 true
        · cases layout <;> rfl
        · rw [marker, show (v.high.setWidth 32 == 0xffff0000) = false from by simpa using hit]
          rfl
        · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
      obtain ⟨t, ht, mt, pt, ft, lt, rt, run⟩ := prepareIPv6 e hk mem rfl v.low v.high ld rd
      have mapped : isMapped v = false := by
        unfold isMapped
        rw [show (v.high.setWidth 32 == 0xffff0000) = false from by simpa using hit]
        exact Bool.and_false _
      refine ⟨t, ht, mt, pt, ?_, ?_, ?_, ?_⟩
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using ft
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using lt
      · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using rt
      · change Traverses layout base s (ipv6Path v) a t
        simp only [ipv6Path, low, mapped, bne_self_eq_false, Bool.false_eq_true, if_false]
        exact .cons sa (.cons sb (.cons sc (.cons sd (.cons sf (.cons sg run)))))
  · let f := d.setRip (sitePC layout base 24)
    have hf := hd.movePC (sitePC layout base 24)
    have sd : Site layout base s d f 11 := by
      apply conditionAt e hd 11 24 pcd .ne (if isMac layout then 41 else 39) 2 true
      · cases layout <;> rfl
      · rw [test, show (v.low == 0) = false from by simpa using low]
        rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    obtain ⟨t, ht, mt, pt, ft, lt, rt, run⟩ := prepareIPv6 e hf mem rfl v.low v.high ld rd
    have mapped : isMapped v = false := by
      unfold isMapped
      rw [show (v.low == 0) = false from by simpa using low]
      rfl
    refine ⟨t, ht, mt, pt, ?_, ?_, ?_, ?_⟩
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using ft
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using lt
    · simpa only [← show v = value s from rfl, ipv6Address, mapped, Bool.false_eq_true, if_false] using rt
    · change Traverses layout base s (ipv6Path v) a t
      rw [ipv6Path, show (v.low != 0) = true from by simpa using low]
      exact .cons sa (.cons sb (.cons sc (.cons sd run)))

end Libp2p.ShellAddress.X86_64
