import Proofs.QAckedX86_64Call

namespace Libp2p.QAcked.X86_64

open X86

variable [placement : Placement]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def setupState (base : Val) (s : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s else
    let depth := if 15 ≤ i then 112 else if 7 ≤ i then 104 else 8 * i
    let regs := { s.regs with rsp := s.regs.rsp - BitVec.ofNat 64 depth }
    let regs := if 8 ≤ i then regs.set .rbx (ack s) else regs
    let regs := if 9 ≤ i then regs.set .r12 (node s) else regs
    let regs := if 10 ≤ i then regs.set .rdi (s.mem.readSize .q (ack s)) else regs
    let regs := if 12 ≤ i then regs.set .rdi (node s) else regs
    let regs := if 13 ≤ i then regs.set .rsi (slot s 5) else regs
    let regs := if 14 ≤ i then regs.set .rdx (slot s 6) else regs
    { s with
      regs := regs
      flags := if 7 ≤ i then Flags.sub .q (s.regs.rsp - 48#64) 56#64 s.flags else s.flags
      mem := spent base s (if 15 ≤ i then 8 else if 11 ≤ i then 7 else min i 6)
      rip := if 15 ≤ i then leaf base else site base i }

def ready (base : Val) (s : Cpu) := setupState base s 15

theorem ready_args (base : Val) (s : Cpu) (live : s.ms = none) : Prepared base s (ready base s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, live⟩

private theorem stage {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (i k : Nat) (bound : i < 34)
    (live : (setupState base s i).ms = none)
    (mem : (setupState base s i).mem = spent base s k)
    (pc : (setupState base s i).rip = site base i) (event : Event)
    (execution : step instructions[i]! (setupState base s i) = setupState base s (i + 1))
    (observation : observed (setupState base s i) instructions[i]! = event) :
    Retires base [event] (setupState base s i) (setupState base s (i + 1)) :=
  one ⟨i, bound⟩ live pc (mem.symm ▸ spent_loaded entry k) execution observation

omit placement in
private theorem mask (a : Val) : a &&& 0xffffffffffffffff#64 = a := BitVec.and_allOnes

omit placement in
theorem push_step (s : Cpu) (running : s.ms = none) (r : GPR) (len : Nat) :
    step ⟨.push .q (.reg r), len⟩ s =
      ({s with regs := {s.regs with rsp := s.regs.rsp - 8#64}, mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get r)} : Cpu).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Cpu.readOperand,
    Cpu.getReg, mask]

omit placement in
theorem mov_reg (s : Cpu) (running : s.ms = none) (dst src : GPR) :
    step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s =
      ({s with regs := s.regs.set dst (s.regs.get src)} : Cpu).setRip (s.rip + 3#64) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask, mask]

omit placement in
theorem load_word (s : Cpu) (running : s.ms = none) (dst ptr : GPR) (disp : Val) (len : Nat) :
    step ⟨.mov .q (.reg dst) (.mem {base := some ptr, disp}), len⟩ s =
      ({s with regs := s.regs.set dst (s.mem.readSize .q (s.regs.get ptr + disp))} : Cpu).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.writeView]

omit placement in
theorem store_word (s : Cpu) (running : s.ms = none) (ptr src : GPR) (disp : Val) (len : Nat) :
    step ⟨.mov .q (.mem {base := some ptr, disp}) (.reg src), len⟩ s =
      ({s with mem := s.mem.writeSize .q (s.regs.get ptr + disp) (s.regs.get src)} : Cpu).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, mask]

omit placement in
theorem lea_stack (s : Cpu) (running : s.ms = none) (dst : GPR) (disp : Val) :
    step ⟨.lea .q dst {base := some .rsp, disp}, 5⟩ s =
      ({s with regs := s.regs.set dst (s.regs.rsp + disp)} : Cpu).setRip (s.rip + 5#64) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

omit placement in
theorem subtract_stack (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s =
      ({s with regs := {s.regs with rsp := s.regs.rsp - 56#64}, flags := Flags.sub .q s.regs.rsp 56#64 s.flags} : Cpu).setRip (s.rip + 4#64) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask]

private theorem stage0 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 0, [(true, slot s 13, 8)])]
      (setupState base s 0) (setupState base s 1) := by
  let t := setupState base s 0
  have addr : t.regs.rsp - 8#64 = slot s 13 := by
    change s.regs.rsp - 8#64 = s.regs.rsp - 112#64 + 104#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 1 = site base 1 := by
    change s.rip + 1#64 = base + 1#64
    rw [entry.entryPC]
  apply stage entry 0 0 (by decide) entry.running rfl (by simpa [setupState, site, offsets] using entry.entryPC) _
  · refine (push_step t entry.running .rbx 1).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .rbx)} : Cpu).setRip (t.rip + BitVec.ofNat 64 1) = _
    rw [addr, afterPC]
    have sp : slot s 13 = (setupState base s 1).regs.rsp := by
      change s.regs.rsp - 112#64 + 104#64 = s.regs.rsp - 8#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 13) (t.regs.get .rbx) = spent base s 1 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 13}, mem := spent base s 1} : Cpu).setRip (site base 1) =
        ({t with regs := {t.regs with rsp := (setupState base s 1).regs.rsp}, mem := spent base s 1} : Cpu).setRip (site base 1) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 1} : Cpu).setRip (site base 1)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    simp [t, setupState, site, offsets, entry.entryPC]

private theorem stage1 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 1, [(true, slot s 12, 8)])]
      (setupState base s 1) (setupState base s 2) := by
  let t := setupState base s 1
  have addr : t.regs.rsp - 8#64 = slot s 12 := by
    change s.regs.rsp - 8#64 - 8#64 = s.regs.rsp - 112#64 + 96#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 1 = site base 2 := by
    change base + 1#64 + 1#64 = base + 2#64
    rw [BitVec.add_assoc]
    rfl
  apply stage entry 1 1 (by decide) entry.running rfl rfl _
  · refine (push_step t entry.running .rbp 1).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .rbp)} : Cpu).setRip (t.rip + BitVec.ofNat 64 1) = _
    rw [addr, afterPC]
    have sp : slot s 12 = (setupState base s 2).regs.rsp := by
      change s.regs.rsp - 112#64 + 96#64 = s.regs.rsp - 16#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 12) (t.regs.get .rbp) = spent base s 2 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 12}, mem := spent base s 2} : Cpu).setRip (site base 2) =
        ({t with regs := {t.regs with rsp := (setupState base s 2).regs.rsp}, mem := spent base s 2} : Cpu).setRip (site base 2) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 2} : Cpu).setRip (site base 2)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    rfl

private theorem stage2 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 2, [(true, slot s 11, 8)])]
      (setupState base s 2) (setupState base s 3) := by
  let t := setupState base s 2
  have addr : t.regs.rsp - 8#64 = slot s 11 := by
    change s.regs.rsp - 16#64 - 8#64 = s.regs.rsp - 112#64 + 88#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 2 = site base 3 := by
    change base + 2#64 + 2#64 = base + 4#64
    rw [BitVec.add_assoc]
    rfl
  apply stage entry 2 2 (by decide) entry.running rfl rfl _
  · refine (push_step t entry.running .r12 2).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .r12)} : Cpu).setRip (t.rip + BitVec.ofNat 64 2) = _
    rw [addr, afterPC]
    have sp : slot s 11 = (setupState base s 3).regs.rsp := by
      change s.regs.rsp - 112#64 + 88#64 = s.regs.rsp - 24#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 11) (t.regs.get .r12) = spent base s 3 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 11}, mem := spent base s 3} : Cpu).setRip (site base 3) =
        ({t with regs := {t.regs with rsp := (setupState base s 3).regs.rsp}, mem := spent base s 3} : Cpu).setRip (site base 3) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 3} : Cpu).setRip (site base 3)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    rfl

private theorem stage3 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 3, [(true, slot s 10, 8)])]
      (setupState base s 3) (setupState base s 4) := by
  let t := setupState base s 3
  have addr : t.regs.rsp - 8#64 = slot s 10 := by
    change s.regs.rsp - 24#64 - 8#64 = s.regs.rsp - 112#64 + 80#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 2 = site base 4 := by
    change base + 4#64 + 2#64 = base + 6#64
    rw [BitVec.add_assoc]
    rfl
  apply stage entry 3 3 (by decide) entry.running rfl rfl _
  · refine (push_step t entry.running .r13 2).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .r13)} : Cpu).setRip (t.rip + BitVec.ofNat 64 2) = _
    rw [addr, afterPC]
    have sp : slot s 10 = (setupState base s 4).regs.rsp := by
      change s.regs.rsp - 112#64 + 80#64 = s.regs.rsp - 32#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 10) (t.regs.get .r13) = spent base s 4 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 10}, mem := spent base s 4} : Cpu).setRip (site base 4) =
        ({t with regs := {t.regs with rsp := (setupState base s 4).regs.rsp}, mem := spent base s 4} : Cpu).setRip (site base 4) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 4} : Cpu).setRip (site base 4)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    rfl

private theorem stage4 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 4, [(true, slot s 9, 8)])]
      (setupState base s 4) (setupState base s 5) := by
  let t := setupState base s 4
  have addr : t.regs.rsp - 8#64 = slot s 9 := by
    change s.regs.rsp - 32#64 - 8#64 = s.regs.rsp - 112#64 + 72#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 2 = site base 5 := by
    change base + 6#64 + 2#64 = base + 8#64
    rw [BitVec.add_assoc]
    rfl
  apply stage entry 4 4 (by decide) entry.running rfl rfl _
  · refine (push_step t entry.running .r14 2).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .r14)} : Cpu).setRip (t.rip + BitVec.ofNat 64 2) = _
    rw [addr, afterPC]
    have sp : slot s 9 = (setupState base s 5).regs.rsp := by
      change s.regs.rsp - 112#64 + 72#64 = s.regs.rsp - 40#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 9) (t.regs.get .r14) = spent base s 5 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 9}, mem := spent base s 5} : Cpu).setRip (site base 5) =
        ({t with regs := {t.regs with rsp := (setupState base s 5).regs.rsp}, mem := spent base s 5} : Cpu).setRip (site base 5) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 5} : Cpu).setRip (site base 5)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    rfl

private theorem stage5 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (entry : Entry base s q) :
    Retires base [(site base 5, [(true, slot s 8, 8)])]
      (setupState base s 5) (setupState base s 6) := by
  let t := setupState base s 5
  have addr : t.regs.rsp - 8#64 = slot s 8 := by
    change s.regs.rsp - 40#64 - 8#64 = s.regs.rsp - 112#64 + 64#64
    bv_omega
  have afterPC : t.rip + BitVec.ofNat 64 2 = site base 6 := by
    change base + 8#64 + 2#64 = base + 10#64
    rw [BitVec.add_assoc]
    rfl
  apply stage entry 5 5 (by decide) entry.running rfl rfl _
  · refine (push_step t entry.running .r15 2).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 8#64}, mem := t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get .r15)} : Cpu).setRip (t.rip + BitVec.ofNat 64 2) = _
    rw [addr, afterPC]
    have sp : slot s 8 = (setupState base s 6).regs.rsp := by
      change s.regs.rsp - 112#64 + 64#64 = s.regs.rsp - 48#64
      bv_omega
    have memory : t.mem.writeSize .q (slot s 8) (t.regs.get .r15) = spent base s 6 := by
      rfl
    rw [memory]
    have shape : ({t with regs := {t.regs with rsp := slot s 8}, mem := spent base s 6} : Cpu).setRip (site base 6) =
        ({t with regs := {t.regs with rsp := (setupState base s 6).regs.rsp}, mem := spent base s 6} : Cpu).setRip (site base 6) :=
      congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 6} : Cpu).setRip (site base 6)) sp
    exact shape.trans rfl
  · change (t.rip, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    rfl

private theorem stage6 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 6, [])] (setupState base s 6) (setupState base s 7) := by
  let t := setupState base s 6
  have pc : t.rip + BitVec.ofNat 64 4 = site base 7 := by
    change base + 10#64 + 4#64 = base + 14#64
    rw [BitVec.add_assoc]
    rfl
  apply stage e 6 6 (by decide) e.running rfl rfl _
  · refine (subtract_stack t e.running).trans ?_
    change ({t with regs := {t.regs with rsp := t.regs.rsp - 56#64}, flags := Flags.sub .q t.regs.rsp 56#64 t.flags} : Cpu).setRip (t.rip + 4#64) = _
    rw [pc]
    have rsp : t.regs.rsp - 56#64 = s.regs.rsp - 104#64 := by
      change s.regs.rsp - 48#64 - 56#64 = _
      rw [BitVec.sub_sub]
      rfl
    rw [rsp]
    rfl
  · rfl

private theorem stage7 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 7, [])] (setupState base s 7) (setupState base s 8) := by
  let t := setupState base s 7
  have pc : t.rip + BitVec.ofNat 64 3 = site base 8 := by
    change base + 14#64 + 3#64 = base + 17#64
    rw [BitVec.add_assoc]
    rfl
  apply stage e 7 6 (by decide) e.running rfl rfl _
  · refine (mov_reg t e.running .rbx .rdi).trans ?_
    change ({t with regs := t.regs.set .rbx (t.regs.get .rdi)} : Cpu).setRip (t.rip + 3#64) = _
    rw [pc]
    rfl
  · rfl

private theorem stage8 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 8, [])] (setupState base s 8) (setupState base s 9) := by
  let t := setupState base s 8
  have pc : t.rip + BitVec.ofNat 64 3 = site base 9 := by
    change base + 17#64 + 3#64 = base + 20#64
    rw [BitVec.add_assoc]
    rfl
  apply stage e 8 6 (by decide) e.running rfl rfl _
  · refine (mov_reg t e.running .r12 .rsi).trans ?_
    change ({t with regs := t.regs.set .r12 (t.regs.get .rsi)} : Cpu).setRip (t.rip + 3#64) = _
    rw [pc]
    rfl
  · rfl

private theorem stage9 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 9, [(false, ack s, 8)])] (setupState base s 9) (setupState base s 10) := by
  let t := setupState base s 9
  have pc : t.rip + BitVec.ofNat 64 3 = site base 10 := by
    change base + 20#64 + 3#64 = base + 23#64
    rw [BitVec.add_assoc]
    rfl
  apply stage e 9 6 (by decide) e.running rfl rfl _
  · refine (load_word t e.running .rdi .rbx 0 3).trans ?_
    change ({t with regs := t.regs.set .rdi (t.mem.readSize .q (ack s + 0#64))} : Cpu).setRip (t.rip + 3#64) = _
    rw [pc, BitVec.add_zero]
    have agreement : MplexHeader.X86_64.Memory.Agree t.mem s.mem (ack s) 8 := by
      apply spent_agree base s 6
      intro a arg sp
      apply e.ackFrame a _ sp
      obtain ⟨k, bound, rfl⟩ := arg
      exact ⟨k, by change k < 16; omega, rfl⟩
    rw [read_agree (size := .q) agreement]
    rfl
  · change QStreamOf.X86_64.observation t ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ = _
    simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, t, setupState, Regs.set]

private theorem stage10 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 10, [(true, slot s 5, 8)])] (setupState base s 10) (setupState base s 11) := by
  let t := setupState base s 10
  have pc : t.rip + BitVec.ofNat 64 5 = site base 11 := by
    change base + 23#64 + 5#64 = base + 28#64
    rw [BitVec.add_assoc]
    rfl
  have addr : t.regs.rsp + 32#64 = slot s 5 := by
    change s.regs.rsp - 104#64 + 32#64 = s.regs.rsp - 112#64 + 40#64
    bv_omega
  apply stage e 10 6 (by decide) e.running rfl rfl _
  · refine (store_word t e.running .rsp .rdi 32 5).trans ?_
    change ({t with mem := t.mem.writeSize .q (t.regs.rsp + 32#64) (s.mem.readSize .q (ack s))} : Cpu).setRip (t.rip + 5#64) = _
    rw [pc, addr]
    rfl
  · change QStreamOf.X86_64.observation t ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ = _
    simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, addr, t, setupState, Regs.set]
    exact addr

private theorem stage11 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 11, [])] (setupState base s 11) (setupState base s 12) := by
  let t := setupState base s 11
  have pc : t.rip + BitVec.ofNat 64 3 = site base 12 := by
    change base + 28#64 + 3#64 = base + 31#64
    rw [BitVec.add_assoc]
    rfl
  apply stage e 11 7 (by decide) e.running rfl rfl _
  · refine (mov_reg t e.running .rdi .r12).trans ?_
    change ({t with regs := t.regs.set .rdi (t.regs.get .r12)} : Cpu).setRip (t.rip + 3#64) = _
    rw [pc]
    rfl
  · rfl

private theorem stage12 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 12, [])] (setupState base s 12) (setupState base s 13) := by
  let t := setupState base s 12
  have pc : t.rip + BitVec.ofNat 64 5 = site base 13 := by
    change base + 31#64 + 5#64 = base + 36#64
    rw [BitVec.add_assoc]
    rfl
  have addr : t.regs.rsp + 32#64 = slot s 5 := by
    change s.regs.rsp - 104#64 + 32#64 = s.regs.rsp - 112#64 + 40#64
    bv_omega
  apply stage e 12 7 (by decide) e.running rfl rfl _
  · refine (lea_stack t e.running .rsi 32).trans ?_
    change ({t with regs := t.regs.set .rsi (t.regs.rsp + 32#64)} : Cpu).setRip (t.rip + 5#64) = _
    rw [pc, addr]
    rfl
  · rfl

private theorem stage13 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 13, [])] (setupState base s 13) (setupState base s 14) := by
  let t := setupState base s 13
  have pc : t.rip + BitVec.ofNat 64 5 = site base 14 := by
    change base + 36#64 + 5#64 = base + 41#64
    rw [BitVec.add_assoc]
    rfl
  have addr : t.regs.rsp + 40#64 = slot s 6 := by
    change s.regs.rsp - 104#64 + 40#64 = s.regs.rsp - 112#64 + 48#64
    bv_omega
  apply stage e 13 7 (by decide) e.running rfl rfl _
  · refine (lea_stack t e.running .rdx 40).trans ?_
    change ({t with regs := t.regs.set .rdx (t.regs.rsp + 40#64)} : Cpu).setRip (t.rip + 5#64) = _
    rw [pc, addr]
    rfl
  · rfl


omit placement in
theorem execute_call (s : Cpu) (running : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    step ⟨.call (.rel disp), 5⟩ s =
      ({s with regs := {s.regs with rsp := s.regs.rsp - 8#64}, mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64)} : Cpu).setRip (s.rip + 5#64 + disp) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, target, Value.writeView, Value.trunc, Size.mask, mask]

private theorem stage14 {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base [(site base 14, [(true, slot s 0, 8)])] (setupState base s 14) (ready base s) := by
  let t := setupState base s 14
  have ret : t.rip + 5#64 = base + 46#64 := by
    change base + 41#64 + 5#64 = _
    rw [BitVec.add_assoc]
    rfl
  have pc : t.rip + 5#64 + callDelta = leaf base := by rw [ret, call_target]
  have addr : t.regs.rsp - 8#64 = frame s := by
    change s.regs.rsp - 104#64 - 8#64 = s.regs.rsp - 112#64
    rw [BitVec.sub_sub]
    rfl
  apply stage e 14 7 (by decide) e.running rfl rfl _
  · refine (execute_call t e.running callDelta (pc.symm ▸ e.calleeCanonical)).trans ?_
    rw [pc, addr, ret]
    have slot0 : frame s = slot s 0 := by simp [slot]
    rw [slot0]
    change ({t with regs := {t.regs with rsp := slot s 0}, mem := t.mem.writeSize .q (slot s 0) (base + 46#64)} : Cpu).setRip (leaf base) = _
    have memory : t.mem.writeSize .q (slot s 0) (base + 46#64) = spent base s 8 := rfl
    rw [memory]
    exact congrArg (fun rsp => ({t with regs := {t.regs with rsp := rsp}, mem := spent base s 8} : Cpu).setRip
      (leaf base)) slot0.symm
  · change (site base 14, [(true, t.regs.rsp - 8#64, 8)]) = _
    rw [addr]
    simp [slot]

theorem setup_steps {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Retires base (setupTrace base s) s (ready base s) :=
  (stage0 e).append ((stage1 e).append ((stage2 e).append ((stage3 e).append ((stage4 e).append ((stage5 e).append ((stage6 e).append ((stage7 e).append ((stage8 e).append ((stage9 e).append ((stage10 e).append ((stage11 e).append ((stage12 e).append ((stage13 e).append (stage14 e))))))))))))))

theorem call_steps {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    ∃ t, Retires base (setupTrace base s ++ lookupTrace base s q) s t ∧ LookupExit (ready base s) t q := by
  have prepared := ready_args base s e.running
  obtain ⟨t, run, exits⟩ := lookup_execution q (lookup_entry e prepared)
  rw [lookup_trace q prepared] at run
  exact ⟨t, (setup_steps e).append run, exits⟩

end Libp2p.QAcked.X86_64
