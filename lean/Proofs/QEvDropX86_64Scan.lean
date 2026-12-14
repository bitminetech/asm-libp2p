import Proofs.QEvDropX86_64Setup

namespace Libp2p.QEvDrop.X86_64

open X86
open Copy.X86_64 (quiet)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

theorem Retires.append {base : Val} {s t u : Cpu} {left right : List Observation}
    (a : Retires base left s t) (b : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction a with
  | done => exact b
  | next one rest ih => exact .next one (ih b)

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem test_effect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[4]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = (s.regs.rsi == 0) := by
  rw [show instructions[4]! = (⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, and_full]

private theorem compare_effect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[6]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.cf = decide (s.regs.rcx.toNat < s.regs.rdx.toNat) := by
  rw [show instructions[6]! = (⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

private theorem branch_effect (s : Cpu) (condition : Cc) (disp : Val) (live : s.ms = none)
    (safe : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jcc condition disp, 2⟩ s =
      s.setRip (if condition.eval s.flags then s.rip + 2#64 + disp else s.rip + 2#64) := by
  cases take : condition.eval s.flags <;> simp [step, Cpu.stopped, live, Op.lockIllegal, take, Cpu.setRipChecked, Cpu.setRip, safe]

private theorem add_size (s : Cpu) (live : s.ms = none) :
    let t := step instructions[8]! s
    t.rip = s.rip + 5 ∧ t.regs = {s.regs with rcx :=
      s.regs.rcx + (s.mem.readSize .q (s.regs.rdi + 24 + s.regs.rcx)) } ∧
    t.mem = s.mem ∧ t.ms = none := by
  rw [show instructions[8]! = (⟨.bin .add .q (.reg .rcx)
    (.mem {base := some .rdi, index := some .rcx, disp := 24}), 5⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full,
    Flags.addResult, Flags.subResult, BitVec.add_assoc, BitVec.add_comm 24#64]

private theorem decrement (s : Cpu) (live : s.ms = none) :
    let t := step instructions[9]! s
    t.rip = s.rip + 3 ∧ t.regs = {s.regs with rsi := s.regs.rsi - 1} ∧ t.mem = s.mem ∧ t.ms = none := by
  rw [show instructions[9]! = (⟨.un .dec .q (.reg .rsi), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full, Flags.subResult]

structure LoopAt (base : Val) (s : Cpu) (state : Val) (cursor accepted : Nat) (remaining : Events) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = site base 4
  stateRegister : s.regs.rdi = state
  cursorRegister : s.regs.rcx = BitVec.ofNat 64 cursor
  bytesRegister : s.regs.rdx = BitVec.ofNat 64 (cursor + byteCount remaining)
  acceptedRegister : s.regs.rsi = BitVec.ofNat 64 accepted
  bytesFit : cursor + byteCount remaining ≤ capacity
  acceptedFits : accepted < 2^64
  headers : scanHeaders s.mem (state + 24) cursor remaining
  widths : ∀ record ∈ remaining, 16 ≤ record.length

def firstTest (base : Val) : List Observation := [event base 4 quiet, event base 5 quiet]
def limitTest (base : Val) : List Observation := [event base 6 quiet, event base 7 quiet]

theorem check_accepted {base s state cursor accepted records}
    (e : LoopAt base s state cursor accepted records) (ret : canonical (site base 11) = true) :
    ∃ t, Retires base (firstTest base) s t ∧
      t.rip = site base (if accepted = 0 then 11 else 6) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[4]! s
  let t := step instructions[5]! a
  obtain ⟨rip, regs, mem, live, flag⟩ := test_effect s e.live
  have aPC : a.rip = site base 5 := by
    rw [show a.rip = _ from rip, e.pc]
    simp only [site, BitVec.add_assoc]
    rfl
  have aImage : HasImage base a.mem := mem.symm ▸ e.image
  have target : a.rip + 2#64 + 15#64 = site base 11 := by
    rw [aPC]; simp only [site, BitVec.add_assoc]; rfl
  have next : a.rip + 2#64 = site base 6 := by
    rw [aPC]; simp only [site, BitVec.add_assoc]; rfl
  have bits : (BitVec.ofNat 64 accepted == 0) = decide (accepted = 0) := by
    by_cases zero : accepted = 0
    · subst accepted; decide
    · have notZero : BitVec.ofNat 64 accepted ≠ 0 := by
        intro exactZero
        have equal := congrArg BitVec.toNat exactZero
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt e.acceptedFits] at equal
        exact zero equal
      rw [decide_eq_false zero]
      cases equal : (BitVec.ofNat 64 accepted == 0)
      · rfl
      · exact False.elim (notZero (eq_of_beq equal))
  have first : Step base s a (event base 4 quiet) := by
    apply wrapper_step 4 e.image e.live e.pc rfl
    change (⟨s.rip, 3, none, none⟩ : Observation) = _
    rw [e.pc]
    rfl
  have checked : Step base a t (event base 5 quiet) := by
    apply wrapper_step 5 aImage live aPC rfl
    change (⟨a.rip, 2, none, none⟩ : Observation) = _
    rw [aPC]
    rfl
  have effect : t = a.setRip (site base (if accepted = 0 then 11 else 6)) := by
    change step ⟨.jcc .e 15, 2⟩ a = _
    rw [branch_effect a .e 15 live (target ▸ ret)]
    have zf : a.flags.zf = (s.regs.rsi == 0) := flag
    change a.setRip (if Cc.e.eval a.flags then a.rip + 2#64 + 15#64 else a.rip + 2#64) = _
    rw [target, next]
    simp only [Cc.eval, zf, e.acceptedRegister, bits, decide_eq_true_eq]
    split <;> rfl
  refine ⟨t, .next first (.next checked .done), ?_, ?_, ?_, ?_⟩
  · rw [effect]; rfl
  · rw [effect]; exact regs
  · rw [effect]; exact mem
  · rw [effect]; exact live

theorem check_end {base : Val} {s : Cpu}
    (image : HasImage base s.mem) (running : s.ms = none) (pc : s.rip = site base 6)
    (ret : canonical (site base 11) = true) :
    ∃ t, Retires base (limitTest base) s t ∧
      t.rip = site base (if s.regs.rcx.toNat < s.regs.rdx.toNat then 8 else 11) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[6]! s
  let t := step instructions[7]! a
  obtain ⟨rip, regs, mem, live, flag⟩ := compare_effect s running
  have aPC : a.rip = site base 7 := by
    rw [show a.rip = _ from rip, pc]
    simp only [site, BitVec.add_assoc]
    rfl
  have target : a.rip + 2#64 + 10#64 = site base 11 := by rw [aPC]; simp only [site, BitVec.add_assoc]; rfl
  have next : a.rip + 2#64 = site base 8 := by rw [aPC]; simp only [site, BitVec.add_assoc]; rfl
  have aImage : HasImage base a.mem := mem.symm ▸ image
  have first : Step base s a (event base 6 quiet) := by
    apply wrapper_step 6 image running pc rfl
    change (⟨s.rip, 3, none, none⟩ : Observation) = _
    rw [pc]
    rfl
  have checked : Step base a t (event base 7 quiet) := by
    apply wrapper_step 7 aImage live aPC rfl
    change (⟨a.rip, 2, none, none⟩ : Observation) = _
    rw [aPC]
    rfl
  have effect : t = a.setRip (site base (if s.regs.rcx.toNat < s.regs.rdx.toNat then 8 else 11)) := by
    change step ⟨.jcc .ae 10, 2⟩ a = _
    rw [branch_effect a .ae 10 live (target ▸ ret)]
    have cf : a.flags.cf = decide (s.regs.rcx.toNat < s.regs.rdx.toNat) := flag
    change a.setRip (if Cc.ae.eval a.flags then a.rip + 2#64 + 10#64 else a.rip + 2#64) = _
    rw [target, next]
    by_cases h : s.regs.rcx.toNat < s.regs.rdx.toNat <;> simp [Cc.eval, cf, h]
  refine ⟨t, .next first (.next checked .done), ?_, ?_, ?_, ?_⟩
  · rw [effect]; rfl
  · rw [effect]; exact regs
  · rw [effect]; exact mem
  · rw [effect]; exact live

private theorem relative_jump (s : Cpu) (live : s.ms = none) (disp : Val)
    (canonicalTarget : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jmp (.rel disp), 2⟩ s = s.setRip (s.rip + 2#64 + disp) := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal]
  change s.setRipChecked (s.rip + 2#64 + disp) = _
  unfold Cpu.setRipChecked
  rw [if_pos canonicalTarget]
  rfl

set_option maxRecDepth 1000000 in
private theorem advance_record_core {base : Val} {s a b t : Cpu}
    (aStep : a = step instructions[8]! s)
    (bStep : b = step instructions[9]! a)
    (tStep : t = step instructions[10]! b)
    (image : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = site base 8)
    (repeatAt : canonical (site base 4) = true) :
    ∃ t, Retires base [event base 8 (some (s.regs.rdi + 24 + s.regs.rcx, 8), none),
      event base 9 quiet, event base 10 quiet] s t ∧
    t.rip = site base 4 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs = { s.regs with
      rcx := s.regs.rcx + (s.mem.readSize .q (s.regs.rdi + 24 + s.regs.rcx))
      rsi := s.regs.rsi - 1 } := by
  obtain ⟨aRip, aRegs, aMem, aLive⟩ := add_size s live
  rw [← aStep] at aRip aRegs aMem aLive
  obtain ⟨bRip, bRegs, bMem, bLive⟩ := decrement a aLive
  rw [← bStep] at bRip bRegs bMem bLive
  have aPC : a.rip = site base 9 := by
    rw [show a.rip = _ from aRip, pc]
    simp only [site, BitVec.add_assoc]
    rfl
  have bPC : b.rip = site base 10 := by
    rw [show b.rip = _ from bRip, aPC]
    simp only [site, BitVec.add_assoc]
    rfl
  have target : b.rip + 2#64 + (-20#64) = site base 4 := by
    rw [bPC]
    simp only [site, BitVec.add_assoc]
    rfl
  have effect : t = b.setRip (site base 4) :=
    tStep.trans ((relative_jump b bLive (-20#64) (target ▸ repeatAt)).trans (congrArg b.setRip target))
  have imageA : HasImage base a.mem := aMem.symm ▸ image
  have imageB : HasImage base b.mem := bMem.symm ▸ imageA
  have sizeStep : Step base s a (event base 8 (some (s.regs.rdi + 24 + s.regs.rcx, 8), none)) := by
    rw [aStep]
    apply wrapper_step 8 image live pc rfl
    change (⟨s.rip, 5, some (({base := some .rdi, index := some .rcx, disp := 24} : Ea).addr s
      (s.rip + 5), 8), none⟩ : Observation) = _
    rw [pc]
    have address :
        ({base := some .rdi, index := some .rcx, disp := 24} : Ea).addr s (site base 8 + 5) =
          s.regs.rdi + 24 + s.regs.rcx := by
      simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.add_assoc, BitVec.add_comm 24#64]
    rw [address]
    rfl
  have decStep : Step base a b (event base 9 quiet) := by
    rw [bStep]
    apply wrapper_step 9 imageA aLive aPC rfl
    change (⟨a.rip, 3, none, none⟩ : Observation) = _
    rw [aPC]
    rfl
  have loopStep : Step base b t (event base 10 quiet) := by
    rw [tStep]
    apply wrapper_step 10 imageB bLive bPC rfl
    change (⟨b.rip, 2, none, none⟩ : Observation) = _
    rw [bPC]
    rfl
  refine ⟨t, .next sizeStep (.next decStep (.next loopStep .done)), ?_, ?_, ?_, ?_⟩
  · rw [effect]; rfl
  · rw [effect]; exact bMem.trans aMem
  · rw [effect]; exact bLive
  · rw [effect]
    change b.regs = _
    rw [bRegs, aRegs]

private theorem advance_record {base : Val} {s : Cpu}
    (image : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = site base 8)
    (repeatAt : canonical (site base 4) = true) :
    ∃ t, Retires base [event base 8 (some (s.regs.rdi + 24 + s.regs.rcx, 8), none),
      event base 9 quiet, event base 10 quiet] s t ∧
    t.rip = site base 4 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs = { s.regs with
      rcx := s.regs.rcx + (s.mem.readSize .q (s.regs.rdi + 24 + s.regs.rcx))
      rsi := s.regs.rsi - 1 } :=
  advance_record_core rfl rfl rfl image live pc repeatAt

theorem scan_exec {base s state cursor accepted records}
    (e : LoopAt base s state cursor accepted records)
    (donePC : canonical (site base 11) = true) (loopPC : canonical (site base 4) = true) :
    ∃ t, Retires base (scanTrace base (state + 24) cursor records accepted) s t ∧
      t.rip = site base 11 ∧ t.ms = none ∧ t.mem = s.mem ∧
      ∃ left : Nat, t.regs = { s.regs with
        rcx := BitVec.ofNat 64 (cursor + removed records accepted)
        rsi := BitVec.ofNat 64 left } := by
  induction records generalizing s cursor accepted with
  | nil =>
    obtain ⟨a, tested, pc, regs, mem, live⟩ := check_accepted e donePC
    cases accepted with
    | zero =>
      refine ⟨a, tested, ?_, live, mem, 0, ?_⟩
      · simpa using pc
      · rw [regs]
        simp [removed, byteCount, ← e.cursorRegister, ← e.acceptedRegister]
    | succ n =>
      have aPC : a.rip = site base 6 := by simpa using pc
      obtain ⟨t, checked, tPC, tRegs, tMem, tLive⟩ := check_end (mem.symm ▸ e.image) live aPC donePC
      have eq : a.regs.rcx = a.regs.rdx := by rw [regs, e.cursorRegister, e.bytesRegister]; simp [byteCount]
      simp only [eq, Nat.lt_irrefl, if_false] at tPC
      refine ⟨t, tested.append checked, tPC, tLive, tMem.trans mem, n + 1, ?_⟩
      rw [tRegs, regs]
      simp [removed, byteCount, ← e.cursorRegister, ← e.acceptedRegister]
  | cons record rest ih =>
    obtain ⟨a, tested, pc, regs, mem, live⟩ := check_accepted e donePC
    cases accepted with
    | zero =>
      refine ⟨a, tested, ?_, live, mem, 0, ?_⟩
      · simpa using pc
      · rw [regs]
        simp [removed, byteCount, ← e.cursorRegister, ← e.acceptedRegister]
    | succ n =>
      have aPC : a.rip = site base 6 := by simpa using pc
      obtain ⟨b, checked, bPC, bRegs, bMem, bLive⟩ := check_end (mem.symm ▸ e.image) live aPC donePC
      have headers := e.headers
      change s.mem.readSize .q (state + 24 + BitVec.ofNat 64 cursor) = BitVec.ofNat 64 record.length ∧
        scanHeaders s.mem (state + 24) (cursor + record.length) rest at headers
      have counts := e.bytesFit
      have size : 0 < record.length := by
        have min := e.widths record (by simp)
        omega
      have totalSmall : cursor + byteCount (record :: rest) < 2^64 := by
        have bound := e.bytesFit
        unfold capacity at bound
        omega
      have cursorSmall : cursor < 2^64 := by omega
      have less : a.regs.rcx.toNat < a.regs.rdx.toNat := by
        rw [regs, e.cursorRegister, e.bytesRegister, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt cursorSmall, Nat.mod_eq_of_lt totalSmall]
        simp only [byteCount]
        omega
      rw [if_pos less] at bPC
      obtain ⟨c, advanced, cPC, cMem, cLive, cRegs⟩ := advance_record (bMem.symm ▸ mem.symm ▸ e.image)
        bLive bPC loopPC
      have before := bRegs.trans regs
      have beforeMem := bMem.trans mem
      have m : c.mem = s.mem := cMem.trans beforeMem
      have offset : BitVec.ofNat 64 cursor + BitVec.ofNat 64 record.length =
          BitVec.ofNat 64 (cursor + record.length) := by rw [BitVec.ofNat_add]
      have next : LoopAt base c state (cursor + record.length) n rest := by
        refine ⟨m.symm ▸ e.image, cLive, cPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [cRegs, before]; exact e.stateRegister
        · rw [cRegs, before, e.stateRegister, e.cursorRegister, beforeMem, headers.1]
          exact offset
        · rw [cRegs, before, e.bytesRegister]; simp only [byteCount, Nat.add_assoc]
        · rw [cRegs, before, e.acceptedRegister]
          change BitVec.ofNat 64 (n + 1) - 1#64 = _
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        · simp only [byteCount, Nat.add_assoc] at counts
          simpa [Nat.add_assoc] using counts
        · have := e.acceptedFits
          omega
        · rw [m]
          exact headers.2
        · exact fun record seen => e.widths record (by simp [seen])
      obtain ⟨t, tail, tPC, tLive, tMem, left, tRegs⟩ := ih next
      have advanced' : Retires base [event base 8 (some (state + 24 + BitVec.ofNat 64 cursor, 8), none),
          event base 9 quiet, event base 10 quiet] b c := by
        simpa only [before, e.stateRegister, e.cursorRegister] using advanced
      refine ⟨t, ((tested.append checked).append advanced').append tail, tPC, tLive, tMem.trans m, left, ?_⟩
      rw [tRegs, cRegs, before]
      simp [removed, byteCount, Nat.add_assoc]

end Libp2p.QEvDrop.X86_64
