import Proofs.ShellAddressX86_64Path
import Proofs.ShellPollEventsX86_64

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout)
open ShellSize.X86_64 (trunc_quad)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem dword (w : Val) : Value.trunc .d w = (w.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, BitVec.toNat_and, BitVec.toNat_setWidth]
  change (w.toNat &&& (2^32-1)) = (w.setWidth 32).toNat % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp
  omega

theorem halfword (w : Val) : Value.trunc .w w = (w.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, BitVec.toNat_and, BitVec.toNat_setWidth]
  change (w.toNat &&& (2^16-1)) = (w.setWidth 16).toNat % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp
  omega

theorem widened (w : BitVec 32) : Value.trunc .d (w.setWidth 64) = w.setWidth 64 := by
  simp [dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem widened16 (w : BitVec 16) : Value.trunc .d (w.setWidth 64) = w.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [dword]
  simp


theorem regs_write {t : Cpu} {r : GPR} {w : Val} :
    (t.setReg .d r w).regs.get r = Value.trunc .d w := by
  cases r <;> simp [Cpu.setReg, Regs.get, Regs.set, Value.writeView]

theorem loadHalf (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.movx .zero .d .w dst (input off), len⟩ s =
      (s.setReg .d dst (((s.mem.readSize .w (s.regs.rdi + off)).setWidth 16).setWidth 64)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [input, step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Regs.get, halfword, Value.zext]

def compare32 (s : Cpu) (r : GPR) (v : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub .d (Value.trunc .d (s.regs.get r)) (Value.trunc .d v) s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

theorem cmp32 (s : Cpu) (r : GPR) (v : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .d (.reg r) (.imm v),len⟩ s = compare32 s r v len := by
  simp [step, compare32, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Flags.sub, Flags.subResult, Flags.subCF, Flags.subOF,
    Value.trunc, BitVec.and_assoc]
  rfl

theorem cc32 (s : Cpu) (r : GPR) (n : Val) (len : Nat) :
    Cc.eval .e (compare32 s r n len).flags = ((s.regs.get r).setWidth 32 == n.setWidth 32) := by
  simp only [compare32, Cpu.setRip, Cpu.setFlags, Cc.eval, Flags.sub, Flags.fromResult,
    Value.isZero, Flags.subResult, dword]
  have sub (x y : BitVec 32) : (((x.setWidth 64 - y.setWidth 64 : Val).setWidth 32).setWidth 64 == 0) =
      (x == y) := by
    have narrowed : (x.setWidth 64 - y.setWidth 64 : Val).setWidth 32 = x - y := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
      have xb := x.isLt
      have yb := y.isLt
      change ((2^64 - y.toNat % 2^64 + x.toNat % 2^64) % 2^64) % 2^32 =
        (2^32 - y.toNat + x.toNat) % 2^32
      omega
    rw [narrowed]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have narrowed := congrArg (fun u : Val => u.setWidth 32) h
      have zero : x - y = 0 := by
        simpa [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using narrowed
      simpa [BitVec.sub_eq_iff_eq_add] using zero
    · rintro rfl
      simp
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  exact sub _ _

theorem branchNE (flags : Flags) : Cc.eval .ne flags = !Cc.eval .e flags := rfl

theorem jump (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    step ⟨.jmp (.rel off), width⟩ s = s.setRipChecked (s.rip + BitVec.ofNat 64 width + off) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live]

theorem siteCanonical {layout : Layout} {base : Val} {s : Cpu} (e : Entry layout base s) (i : Fin 35) :
    canonical (sitePC layout base i.val) = true := by
  have fits : (offsets layout)[i.val]! < (image layout).length := by
    cases layout <;> decide +revert +kernel
  exact e.code.2 ⟨_, fits⟩

theorem adjacent (layout : Layout) (base : Val) (i : Fin 34) :
    sitePC layout base i.val + BitVec.ofNat 64 (instructions layout)[i.val]!.len =
      sitePC layout base (i.val + 1) := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  cases layout <;> decide +revert +kernel

theorem advanceAt {layout : Layout} {base : Val} {s t u : Cpu}
    (e : Entry layout base s) (h : Stable s t) (i : Fin 34)
    (pc : t.rip = sitePC layout base i.val)
    (effect : step (instructions layout)[i.val]! t =
      u.setRip (t.rip + BitVec.ofNat 64 (instructions layout)[i.val]!.len)) :
    Site layout base s t (u.setRip (sitePC layout base (i.val + 1))) ⟨i.val, by omega⟩ := by
  apply onSite e h _ pc
  rw [effect, pc, adjacent layout base i]

theorem conditionAt {layout : Layout} {base : Val} {s t : Cpu}
    (e : Entry layout base s) (h : Stable s t) (i j : Fin 35)
    (pc : t.rip = sitePC layout base i.val) (cond : Cc) (disp : Val) (width : Nat) (take : Bool)
    (inst : (instructions layout)[i.val]! = ⟨.jcc cond disp,width⟩)
    (truth : cond.eval t.flags = take)
    (arrival : sitePC layout base i.val + BitVec.ofNat 64 width + (if take then disp else 0) =
      sitePC layout base j.val) :
    Site layout base s t (t.setRip (sitePC layout base j.val)) i := by
  apply onSite e h i pc
  rw [inst, ShellSize.X86_64.conditional_branch _ _ _ _ h.running, truth]
  cases take
  · have seq : sitePC layout base i.val + BitVec.ofNat 64 width + 0#64 = sitePC layout base j.val := arrival
    simpa only [Bool.false_eq_true, if_false, pc, BitVec.add_zero] using congrArg t.setRip seq
  · have dest : t.rip + BitVec.ofNat 64 width + disp = sitePC layout base j.val := by
      simpa only [pc, if_true] using arrival
    simp only [if_true, dest, ShellSize.X86_64.checked_branch _ _ (siteCanonical e j)]

theorem jumpAt {layout : Layout} {base : Val} {s t : Cpu}
    (e : Entry layout base s) (h : Stable s t) (i j : Fin 35)
    (pc : t.rip = sitePC layout base i.val) (disp : Val) (width : Nat)
    (inst : (instructions layout)[i.val]! = ⟨.jmp (.rel disp),width⟩)
    (arrival : sitePC layout base i.val + BitVec.ofNat 64 width + disp = sitePC layout base j.val) :
    Site layout base s t (t.setRip (sitePC layout base j.val)) i := by
  apply onSite e h i pc
  rw [inst, jump _ _ _ h.running, pc, arrival, ShellSize.X86_64.checked_branch _ _ (siteCanonical e j)]

end Libp2p.ShellAddress.X86_64
