import Proofs.OutDropX86_64Call
import Proofs.OutDropX86_64Steps
import Proofs.QCloseX86_64Steps

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

theorem atSite {base : Val} {s : Cpu} (i : Fin 29) (loaded : HasImage base s.mem)
    (running : s.ms = none) (pc : s.rip = site base i.val) :
    Step base s (step instructions[i.val]! s) (observe s instructions[i.val]!) :=
  .wrapper i pc running (fetch_site base s i loaded pc)

private theorem advance (base : Val) (i j width : Nat)
    (next : offsets[i]! + width = offsets[j]!) :
    site base i + BitVec.ofNat 64 width = site base j := by
  unfold site
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

local instance (len count : Nat) : Decidable (accepts len count) :=
  inferInstanceAs (Decidable (count ≤ len ∧ len ≤ capacity))

private theorem full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem above (old sent : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q sent old flags) = decide (old.toNat < sent.toNat) := by
    simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Flags.subCF, Value.isZero, Value.uval,
      Value.trunc, Size.mask, full]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    have zero : sent - old = 0#64 ↔ sent = old := by
      constructor
      · intro same
        have after := congrArg (fun v => v + old) same
        simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using after
      · intro h
        rw [h, BitVec.sub_self]
    have z : (sent - old == 0#64) = decide (sent = old) :=
      Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]; exact zero)
    have mask (v : Val) : v &&& 18446744073709551615 = v := BitVec.and_allOnes
    simp only [mask]
    change (¬sent.toNat < old.toNat) ∧ (sent - old == 0#64) = false ↔ _
    rw [z]
    simp only [decide_eq_false_iff_not]
    rw [← BitVec.toNat_inj]
    omega

private theorem cmpImm (s : Cpu) (running : s.ms = none) :
    let t := step instructions[2]! s
    t.regs = s.regs ∧ t.rip = s.rip + 7 ∧ t.mem = s.mem ∧ t.ms = none ∧
    Cc.eval .a t.flags = decide (768 < s.regs.r9.toNat) := by
  rw [show instructions[2]! = (⟨.bin .cmp .q (.reg .r9) (.imm 768), 7⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, above, Value.trunc, Size.mask, full]

private theorem cmpReg (s : Cpu) (running : s.ms = none) :
    let t := step instructions[4]! s
    t.regs = s.regs ∧ t.rip = s.rip + 3 ∧ t.mem = s.mem ∧ t.ms = none ∧
    Cc.eval .a t.flags = decide (s.regs.r9.toNat < s.regs.r8.toNat) := by
  rw [show instructions[4]! = (⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, above, Value.trunc, Size.mask, full]

private theorem branchA (s : Cpu) (disp : Val) (running : s.ms = none)
    (target : canonical ((s.rip + 2#64) + disp) = true) :
    let t := step ⟨.jcc .a disp, 2⟩ s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.rip = if Cc.eval .a s.flags then (s.rip + 2#64) + disp else s.rip + 2#64 := by
  cases h : Cc.eval .a s.flags <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked, h, target]

def context (s : Cpu) := (s.flags.df, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.oracle)

private theorem branchContext (s : Cpu) (k : Val) (ok : canonical (s.rip + 2 + k) = true) :
    context (branch s .a k) = context s := by
  unfold branch
  split
  · unfold Cpu.setRipChecked
    rw [if_pos ok]
    rfl
  · rfl

theorem precheck {base : Val} {s : Cpu} (e : Entry base s) :
    ∃ t, Retires base (if capacity < length s then [0,1,2,3].map (wrapperEvent base s)
        else [0,1,2,3,4,5].map (wrapperEvent base s)) s t ∧
      t.regs = {s.regs with r8 := s.mem.readSize .q (input s), r9 := s.mem.readSize .q (state s)} ∧
      t.mem = s.mem ∧ t.ms = none ∧ context t = context s ∧
      t.rip = site base (if accepts (length s) (count s) then 6 else 27) := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  have pc0 : s.rip = site base 0 := by simpa [site, offsets] using e.pc
  obtain ⟨ra, ma, pa, la⟩ := QClose.X86_64.load_word s e.running .r8 .rdi 0 3
  change a.regs = s.regs.set .r8 _ at ra
  have pa : a.rip = site base 1 := by
    change a.rip = _ at pa
    rw [pa, pc0]
    exact advance base 0 1 3 rfl
  obtain ⟨rb, mb, pb, lb⟩ := QClose.X86_64.load_word a la .r9 .rsi 0 3
  change b.regs = a.regs.set .r9 _ at rb
  have rb : b.regs = {s.regs with r8 := s.mem.readSize .q (input s), r9 := s.mem.readSize .q (state s)} := by
    change a.mem = s.mem at ma
    rw [rb, ra, ma]
    simp [Regs.set, Regs.get]
  have pb : b.rip = site base 2 := by
    change b.rip = _ at pb
    rw [pb, pa]
    exact advance base 1 2 3 rfl
  have mab : b.mem = s.mem := mb.trans ma
  obtain ⟨rc, pc, mc, lc, cc⟩ := cmpImm b lb
  have pc : c.rip = site base 3 := by
    change c.rip = _ at pc
    rw [pc, pb]
    exact advance base 2 3 7 rfl
  have jump3 : (c.rip + 2#64) + 107#64 = site base 27 := by
    rw [pc, BitVec.add_assoc]
    exact advance base 3 27 109 rfl
  have jumpOK : canonical (site base 27) = true := e.codeCanonical ⟨122, by decide +kernel⟩
  obtain ⟨rd, md, ld, pd⟩ := branchA c 107 lc (jump3 ▸ jumpOK)
  change d.rip = (if Cc.eval .a c.flags then c.rip + 2#64 + 107#64 else c.rip + 2#64) at pd
  rw [jump3, cc, rb] at pd
  have pass3 : d.rip = if capacity < length s then site base 27 else site base 4 := by
    simpa only [length, capacity, pc, advance base 3 4 2 rfl, decide_eq_true_eq] using pd
  have s0 : Step base s a (wrapperEvent base s 0) := by
    have edge := atSite 0 e.wrapperImage e.running pc0
    simpa [observe, VarintPut.X86_64.observe, wrapperEvent, pc0, instructions, sites,
      Ea.addr, Ea.offset, Regs.get] using edge
  have s1 : Step base a b (wrapperEvent base s 1) := by
    have event : observe a instructions[1]! = wrapperEvent base s 1 := by
      simp [observe, VarintPut.X86_64.observe, wrapperEvent, pa, ra, instructions,
        sites, Ea.addr, Ea.offset, Regs.get, Regs.set]
    rw [← event]
    exact atSite 1 (ma.symm ▸ e.wrapperImage) la pa
  have s2 : Step base b c (wrapperEvent base s 2) := by
    have event : observe b instructions[2]! = wrapperEvent base s 2 := by
      change (⟨b.rip, 7, none, none⟩ : Observation) = _
      rw [pb]
      rfl
    rw [← event]
    exact atSite 2 (mab.symm ▸ e.wrapperImage) lb pb
  have s3 : Step base c d (wrapperEvent base s 3) := by
    have event : observe c instructions[3]! = wrapperEvent base s 3 := by
      change (⟨c.rip, 2, none, none⟩ : Observation) = _
      rw [pc]
      rfl
    rw [← event]
    exact atSite 3 ((mc.trans mab).symm ▸ e.wrapperImage) lc pc
  have md : d.mem = s.mem := md.trans (mc.trans mab)
  have rd : d.regs = _ := rd.trans (rc.trans rb)
  have ca : context a = context s := by rw [show a = _ from instructionEffect0 s e.running]; rfl
  have cb : context b = context s := by rw [show b = _ from instructionEffect1 a la]; exact ca
  have ccx : context c = context s := by rw [show c = _ from instructionEffect2 b lb]; exact cb
  have cd : context d = context s := by
    rw [show d = _ from instructionEffect3 c lc]
    exact (branchContext c 107 (jump3 ▸ jumpOK)).trans ccx
  by_cases large : capacity < length s
  · have reject : ¬ accepts (length s) (count s) := fun valid => Nat.not_lt_of_ge valid.2 large
    exact ⟨d, by simpa only [if_pos large] using
      (Retires.next s0 (.next s1 (.next s2 (.next s3 (.done d))))),
      rd, md, ld, cd, by simpa [large, reject] using pass3⟩
  have pd : d.rip = site base 4 := by simpa [large] using pass3
  let u := step instructions[4]! d
  let t := step instructions[5]! u
  obtain ⟨ru, pu, mu, lu, cu⟩ := cmpReg d ld
  have pu : u.rip = site base 5 := by
    change u.rip = _ at pu
    rw [pu, pd]
    exact advance base 4 5 3 rfl
  have jump5 : (u.rip + 2#64) + 102#64 = site base 27 := by
    rw [pu, BitVec.add_assoc]
    exact advance base 5 27 104 rfl
  obtain ⟨rt, mt, lt, pt⟩ := branchA u 102 lu (jump5 ▸ jumpOK)
  change t.rip = (if Cc.eval .a u.flags then u.rip + 2#64 + 102#64 else u.rip + 2#64) at pt
  rw [jump5, cu, rd] at pt
  have s4 : Step base d u (wrapperEvent base s 4) := by
    have event : observe d instructions[4]! = wrapperEvent base s 4 := by
      change (⟨d.rip, 3, none, none⟩ : Observation) = _
      rw [pd]
      rfl
    rw [← event]
    exact atSite 4 (md.symm ▸ e.wrapperImage) ld pd
  have s5 : Step base u t (wrapperEvent base s 5) := by
    have event : observe u instructions[5]! = wrapperEvent base s 5 := by
      change (⟨u.rip, 2, none, none⟩ : Observation) = _
      rw [pu]
      rfl
    rw [← event]
    exact atSite 5 ((mu.trans md).symm ▸ e.wrapperImage) lu pu
  have ctx : context t = context s := by
    rw [show t = _ from instructionEffect5 u lu]
    apply (branchContext u 102 (jump5 ▸ jumpOK)).trans
    rw [show u = _ from instructionEffect4 d ld]
    exact cd
  refine ⟨t, by simpa only [if_neg large] using
      (Retires.next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.next s5 (.done t))))))),
      rt.trans (ru.trans rd), mt.trans (mu.trans md), lt, ctx, ?_⟩
  change t.rip = (if decide (length s < count s) then site base 27 else u.rip + 2#64) at pt
  by_cases over : length s < count s
  · have rej : ¬ accepts (length s) (count s) := fun v => Nat.not_lt_of_ge v.1 over
    simpa [over, rej] using pt
  · have valid : accepts (length s) (count s) := ⟨Nat.le_of_not_gt over, Nat.le_of_not_gt large⟩
    simpa [over, valid, pu, advance base 5 6 2 rfl] using pt

end Libp2p.OutDrop.X86_64
