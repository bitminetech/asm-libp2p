import Proofs.ShellSockaddrX86_64Operands

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.ShellSize.X86_64 (zero_reg32 compare compare_immediate conditional_branch checked_branch)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

theorem prepare {layout : Layout} {base : Val} {s : Cpu} (entry : Entry layout base s) :
    ∃ t, Stable s t ∧ t.mem = clearNative s.mem s.regs.rsi ∧
      Value.trunc .w t.regs.r8 = (networkPort (addressValue s).port).setWidth 64 ∧
      t.rip = SitePC base (if isIPv6 s then 17 else 10) ∧
      Retires layout base (traceEvents base s (List.range 10)) s t := by
  let a := (s.setReg .q .rcx (addressValue s).family).setRip (SitePC base 1)
  have init : s.rip = SitePC base 0 := by simpa [SitePC, offsets] using entry.pc
  have stepA : Stable s a ∧ ObservedStep layout base s a (SiteEvent base s 0) := by
    simpa [a, addressValue, SitePC, offsets] using
      loadAt entry (Stable.start entry) 0 init .q .rcx 0 3 (by simp) (by decide) rfl
  let b := (a.setReg .q .r8 (addressValue s).port).setRip (SitePC base 2)
  have stepB : Stable s b ∧ ObservedStep layout base a b (SiteEvent base s 1) :=
    loadAt entry stepA.1 1 rfl .q .r8 8 4 (by simp) (by decide) rfl
  let c := rotatedPort b
  have rot := rotate_facts b stepB.1.running
  have hc : Stable s c := stepB.1.rotate
  have pcC : c.rip = SitePC base 3 := by
    change (rotatedPort b).rip = _
    rw [rot.2.1]
    exact afterPC base b 7 5 (by rfl)
  have stepC : ObservedStep layout base b c (SiteEvent base s 2) := onSite entry stepB.1 2 rfl rfl
  have port : Value.trunc .w c.regs.r8 = (networkPort (addressValue s).port).setWidth 64 := by
    change Value.trunc .w (rotatedPort b).regs.r8 = _
    rw [rot.1]
    have value : b.regs.r8 = (addressValue s).port := by simp [b, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
    simpa only [Regs.set, value] using rotate_port (addressValue s).port b.flags.cf
  let d := ((c.undefBit.2.setFlags (Flags.logic .d 0 c.undefBit.1 c.flags)).setReg .d .rax 0).setRip
    (SitePC base 4)
  have hd : Stable s d := ((hc.oracle.setFlags _).setReg _ .rax _ (by simp)).movePC _
  have stepD : ObservedStep layout base c d (SiteEvent base s 3) := by
    apply onSite entry hc 3 pcC
    change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ c = d
    rw [zero_reg32 c .rax 2 hc.running, afterPC base c 12 2 pcC]
    rfl
  have dZero : Value.trunc .q d.regs.rax = 0 := by simp [d, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc]
  let e := ({d with mem := d.mem.writeSize .q (s.regs.rsi + 0) 0}).setRip (SitePC base 5)
  have stepE : Stable s e ∧ ObservedStep layout base d e (SiteEvent base s 4) :=
    storeAt entry hd 4 rfl .q .rax 0 3 0 dZero (by decide) rfl
  let f := ({e with mem := e.mem.writeSize .q (s.regs.rsi + 8) 0}).setRip (SitePC base 6)
  have stepF : Stable s f ∧ ObservedStep layout base e f (SiteEvent base s 5) :=
    storeAt entry stepE.1 5 rfl .q .rax 8 4 0 dZero (by decide) rfl
  let g := ({f with mem := f.mem.writeSize .q (s.regs.rsi + 16) 0}).setRip (SitePC base 7)
  have stepG : Stable s g ∧ ObservedStep layout base f g (SiteEvent base s 6) :=
    storeAt entry stepF.1 6 rfl .q .rax 16 4 0 dZero (by decide) rfl
  let h := ({g with mem := g.mem.writeSize .q (s.regs.rsi + 24) 0}).setRip (SitePC base 8)
  have stepH : Stable s h ∧ ObservedStep layout base g h (SiteEvent base s 7) :=
    storeAt entry stepG.1 7 rfl .q .rax 24 4 0 dZero (by decide) rfl
  let k := compare h .rcx 6 4
  have hk : Stable s k := (stepH.1.setFlags _).movePC _
  have pcK : k.rip = SitePC base 9 := afterPC base h 29 4 (by rfl)
  have stepK : ObservedStep layout base h k (SiteEvent base s 8) :=
    onSite entry stepH.1 8 rfl (compare_immediate h .rcx 6 4 stepH.1.running)
  have equalFamily : Cc.eval .e k.flags = isIPv6 s := by
    rw [cmp_zero]
    have family : h.regs.rcx = (addressValue s).family := by
      change c.regs.rcx = _
      change (rotatedPort b).regs.rcx = _
      rw [rot.1]
      simp [b, a, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
    change (h.regs.rcx == 6) = _
    rw [family]
    rfl
  have targetCanonical : canonical (SitePC base 17) = true := entry.code.2 ⟨61, by
    cases layout <;> decide +kernel⟩
  let t := k.setRip (SitePC base (if isIPv6 s then 17 else 10))
  have stepT : ObservedStep layout base k t (SiteEvent base s 9) := by
    apply onSite entry hk 9 pcK
    change step ⟨.jcc .e 26, 2⟩ k = t
    rw [conditional_branch k .e 26 2 hk.running, equalFamily]
    have normal : k.rip + BitVec.ofNat 64 2 = SitePC base 10 := afterPC base k 33 2 pcK
    rw [normal]
    have reached : SitePC base 10 + 26 = SitePC base 17 := by
      change base + (35 : Val) + 26 = base + 61
      rw [BitVec.add_assoc]
      rfl
    rw [reached, checked_branch _ _ targetCanonical]
    unfold t
    cases isIPv6 s <;> rfl
  refine ⟨t, hk.movePC _, ?_, port, rfl, ?_⟩
  · change h.mem = clearNative s.mem s.regs.rsi
    have initialMem : d.mem = s.mem := rot.2.2.1
    simp only [h, g, f, e, Cpu.setRip, initialMem, clearNative, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  · change Retires layout base (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []) s t
    exact .next stepA.2 (.next stepB.2 (.next stepC (.next stepD (.next stepE.2 (.next stepF.2
      (.next stepG.2 (.next stepH.2 (.next stepK (.next stepT (.done _))))))))))

end Libp2p.ShellSockaddr.X86_64
