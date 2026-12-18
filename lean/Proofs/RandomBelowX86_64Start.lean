import Proofs.RandomBelowX86_64Grants
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

open Crypto.ARM64.Imported (CellsOnRange caller_region_contains_offset)
open Crypto.Baseline (Region)

theorem preserveText (b : Val) (d : Relocation) (m t : Mem) (code : codeAt b d m)
    (same : CellsOnRange (byteView t) (byteView m) b 83) : codeAt b d t := by
  intro j hj
  refine Eq.trans ?_ (code _ hj)
  change (byteView t).read8 _ = (byteView m).read8 _
  unfold Arm64.Memory.read8
  rw [same j hj]

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem reserve (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp - 40} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem increment (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ s
    t.regs = {s.regs with rax := s.regs.rax + 1} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.add, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem putWord (s : Cpu) (live : s.ms = none) (off : Val) :
    let t := step ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.reg .rsi), 5⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q (s.regs.rsp + off) s.regs.rsi ∧
    t.rip = s.rip + 5 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState]

set_option linter.unusedSimpArgs false in
theorem pointToFrame (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s
    t.regs = {s.regs with rsi := s.regs.rsp} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 3 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, mask64, Regs.get, Regs.set, platformState]

set_option linter.unusedSimpArgs false in

theorem pushArea (e : Entry b d r s) :
    let q := buffers b d r s
    (Region.mk (q.pack-8) 8).Valid ∧ ∀ p, (Region.mk (q.pack-8) 8).Contains p → q.child.owned.Contains p := by
  intro q
  have endAt : q.pack-8 = q.child.pack+72 := (BitVec.sub_add_cancel _ _).symm
  have high : q.child.pack.toNat + 80 ≤ 2^64 := e.valid.child.high
  have addr : (q.pack-8).toNat = q.child.pack.toNat + 72 := by
    rw [endAt,BitVec.toNat_add, show (72 : Val).toNat = 72 from rfl,Nat.mod_eq_of_lt (by omega)]
  constructor
  · change (q.pack-8).toNat + 8 ≤ 2^64
    omega
  · intro p hp
    apply e.valid.child.inLocal
    change (q.pack-8).toNat ≤ p.toNat ∧ p.toNat < (q.pack-8).toNat + 8 at hp
    change q.child.pack.toNat ≤ p.toNat ∧ p.toNat < q.child.pack.toNat+80
    constructor <;> omega

theorem reach (e : Entry b d r s) :
    ∃ u, Segment b d (buffers b d r s) 0 s 4 u ∧ Ready b d r s u ∧ saved s u ∧
      (byteView u.mem).read64 ((buffers b d r s).pack+32) = s.regs.rsi ∧
      (byteView u.mem).read64 ((buffers b d r s).pack+40) = returningTo s := by
  let q := buffers b d r s
  have f0 := fetch_step (q := q) 0 (by decide) (by simpa [word,offsets] using e.pc)
    e.live e.code rfl
  let t1 := step (instructions d)[0]! s
  obtain ⟨reg1,mem1,pc1,live1,plat1⟩ := reserve s e.live
  have sp1 : t1.regs.rsp = q.pack := congrArg (·.rsp) reg1
  have f1 := fetch_step (t := t1) (q := q) (d := d) (b := b) 1 (by decide)
    (pc1.trans (congrArg (· + 4) e.pc)) live1 (by rw [show t1.mem = _ from mem1]; exact e.code) (by
      change operands (⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩) t1 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,sp1,show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
      rfl)
  let t2 := step (instructions d)[1]! t1
  obtain ⟨reg2,mem2,pc2,live2,plat2⟩ := putWord t1 live1 32
  have eq2 : byteView t2.mem = (byteView s.mem).write64 (q.pack+32) s.regs.rsi := by
    exact (congrArg byteView mem2).trans (by
      rw [byteView_write64,sp1,show t1.mem = _ from mem1,show t1.regs = _ from reg1])
  have pre : Prepared q (byteView s.mem) (byteView t2.mem) := by
    rw [eq2]
    exact (Prepared.refl q _).push e.valid 32 _ (by decide : 32+8 ≤ 48)
  have code := preserveText b d _ t2.mem e.code (pre.text e.valid)
  have pos2 : t2.rip = b+9 := by
    exact pc2.trans (by rw [show t1.rip = _ from pc1,e.pc,BitVec.add_assoc];rfl)
  have f2 := fetch_step (q := q) (t := t2) 2 (by decide) pos2 live2 code rfl
  let t3 := step (instructions d)[2]! t2
  obtain ⟨reg3,mem3,pc3,live3,plat3⟩ := pointToFrame t2 live2
  have pos3 : t3.rip = b+12 := pc3.trans (by rw [pos2,BitVec.add_assoc]; rfl)
  have sp3 : t3.regs.rsp = q.pack :=
    (congrArg (·.rsp) reg3).trans ((congrArg (·.rsp) reg2).trans sp1)
  have f3 := fetch_step (t := t3) (q := q) (b := b) (d := d) 3 (by decide)
    pos3 live3 (by rw [show t3.mem = _ from mem3];exact code) (by
      change some [Crypto.ARM64.Imported.DataAccess.mk true (t3.regs.rsp-8) 8] = _
      rw [sp3]; rfl)
  have addr : t3.rip + 5 = b + 17 := by rw [pos3,BitVec.add_assoc];rfl
  have can : canonical (t3.rip + 5 + d.signExtend 64) = true := by
    rw [addr]
    apply e.randomCanonical
    have h : q.child.wrapper.Contains (draw b d + word 0) :=
      caller_region_contains_offset _ e.valid.child.wrapper 0 (by decide : 0 < 95)
    simpa [word,draw] using h
  obtain ⟨reg4,mem4,pc4,live4,plat4⟩ := RandomBlock.X86_64.enter t3 live3 _ can
  let u := step (instructions d)[3]! t3
  have sp : u.regs.rsp = q.pack-8 := (congrArg (·.rsp) reg4).trans (congrArg (· - 8) sp3)
  have eq4 : byteView u.mem = (byteView t2.mem).write64 (q.pack-8) (b+17) :=
    (congrArg byteView mem4).trans (by rw [byteView_write64,sp3,addr,show t3.mem = _ from mem3])
  have away (i : Nat) (fit : i+8 ≤ 48) :
      (byteView u.mem).read64 (q.pack+word i) = (byteView t2.mem).read64 (q.pack+word i) := by
    rw [eq4]
    apply RandomBlock.cell64
    intro j
    apply Crypto.ARM64.Imported.write64_cells_outside
    apply Crypto.ARM64.Imported.caller_outside_delta _ (pushArea e).1
    intro hit
    apply e.valid.localStack _ ⟨?_,(pushArea e).2 _ hit⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact e.valid.localAt _ (by change i+j.val < 48; omega)
  refine ⟨u,.snoc (.snoc (.snoc (.snoc .start f0) f1) f2) f3,
    ⟨pc4.trans (congrArg (· + d.signExtend 64) addr),live4,sp,?_,?_,?_,?_⟩,
    ⟨plat4.trans (plat3.trans (plat2.trans plat1)),?_⟩,(away 32 (by decide)).trans ?_,
    (away 40 (by decide)).trans ?_⟩
  · rw [show u.regs = _ from reg4,show t3.regs = _ from reg3,show t2.regs = _ from reg2,show t1.regs = _ from reg1]
  · exact (congrArg (·.rsi) reg4).trans ((congrArg (·.rsi) reg3).trans ((congrArg (·.rsp) reg2).trans sp1))
  · rw [byteView_read64,sp,eq4,RandomBlock.store_load]
  · rw [eq4]
    exact pre.store _ _ (pushArea e).1 (fun p h => Or.inr ((pushArea e).2 p h))
  · intro i
    rw [show u.regs = _ from reg4,show t3.regs = _ from reg3,show t2.regs = _ from reg2,show t1.regs = _ from reg1]
    interval_cases i <;> rfl
  · rw [eq2]; exact RandomBlock.store_load _ _ _
  · rw [eq2]
    refine (laneAfter _ _ _ 4 5 (by decide) (by decide)).trans ?_
    unfold returningTo
    rw [byteView_read64,show q.pack+word (8*5) = s.regs.rsp from BitVec.sub_add_cancel _ _]

end Libp2p.RandomBelow.X86_64
