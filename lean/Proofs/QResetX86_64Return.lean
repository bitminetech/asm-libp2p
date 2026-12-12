import Proofs.QResetX86_64ReturnMemory

namespace Libp2p.QReset.X86_64

open X86
open QEvent.X86_64 (load store)
open VarintLength.X86_64 (ambient)
variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4300000

private theorem tested_nonzero (t : Cpu) :
    Cc.eval .ne (effect 9 t).flags = (t.regs.rax != 0#64) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [effect, Cpu.setRip, Cpu.setFlags, Cc.eval, Flags.logic, Flags.fromResult, Value.trunc, Size.mask, mask, Value.isZero]
  change (t.regs.rax == 0#64) = !(!(t.regs.rax == 0#64))
  exact (Bool.not_not _).symm

omit placement in
private theorem pc_suffix (base : Val) (i j n : Nat)
    (same : offsets[i]! + n = offsets[j]!) : site base i + BitVec.ofNat 64 n = site base j := by
  simp only [site, BitVec.add_assoc, ← BitVec.ofNat_add, same]

theorem checked_at {base : Val} {s t : Cpu} {event : Event} (i : Fin 17)
    (loaded : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = site base i.val)
    (execute : effect i s = t) (access : observed s instructions[i.val]! = event)
    (callable : i.val = 8 → canonical (s.rip + 5 + callDelta) = true)
    (returning : i.val = 16 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Step base s t event :=
  wrapper_step i loaded live pc ((instruction_effect i s live callable returning).trans execute) access

theorem execute_return {base : Val} {s t : Cpu} {q : Input} (e : Entry base s q)
    (atResume : t.rip = resume base) (atStack : t.regs.rsp = frame s)
    (live : t.ms = none) (actual : t.regs.rax = status q) (memory : t.mem = allocated base s q) :
    ∃ u, Retires base (returnTrace base s q) t u ∧
      u.rip = s.mem.readSize .q s.regs.rsp ∧ u.regs.rsp = s.regs.rsp + 8#64 ∧
      u.ms = none ∧ u.regs.rax = status q ∧ u.mem = completeMemory base s q ∧
      ambient u = ambient t ∧ u.oracle.bits = t.oracle.bits ∧
      ∀ r : GPR, r ∉ [GPR.rdx, .rcx, .rsp] → u.regs.get r = t.regs.get r := by
  let tested := effect 9 t
  have sameTest : tested.mem = t.mem ∧ tested.regs = t.regs ∧ tested.ms = t.ms ∧
      tested.rip = t.rip + 3 ∧ ambient tested = ambient t ∧ tested.oracle.bits = t.oracle.bits := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have atTest : tested.rip = site base 10 := by
    rw [sameTest.2.2.2.1, atResume]
    exact pc_suffix base 9 10 3 rfl
  have branchStatus : Cc.eval .ne tested.flags = !decide q.fits := by
    rw [tested_nonzero, actual]
    by_cases fits : q.fits <;> simp [status, fits]
  have tCode : HasImage base t.mem := memory ▸ allocated_loaded e
  have testStep : Step base t tested (site base 9, []) := by
    apply checked_at 9 tCode live atResume rfl
    · change (t.rip, []) = _
      rw [atResume]
      rfl
    · intro impossible; exact False.elim ((by decide : (9 : Fin 17).val ≠ 8) impossible)
    · intro impossible; exact False.elim ((by decide : (9 : Fin 17).val ≠ 16) impossible)
  let branched := tested.setRip (site base (if q.fits then 11 else 15))
  have branchStep : Step base tested branched (site base 10, []) := by
    apply checked_at 10 (sameTest.1 ▸ tCode) (sameTest.2.2.1.trans live) atTest
    · change (if Cc.eval .ne tested.flags then tested.setRipChecked (tested.rip + 2 + 19)
        else tested.setRip (tested.rip + 2)) = branched
      rw [branchStatus, atTest]
      by_cases fits : q.fits
      · simp [fits, branched, pc_suffix base 10 11 2 rfl]
      · have target : site base 10 + 2#64 + 19#64 = site base 15 := by
          rw [BitVec.add_assoc]
          exact pc_suffix base 10 15 21 rfl
        simp [fits, branched, target, Cpu.setRipChecked, e.failureCanonical] <;> rfl
    · change (tested.rip, []) = _
      rw [atTest]
    · intro impossible; exact False.elim ((by decide : (10 : Fin 17).val ≠ 8) impossible)
    · intro impossible; exact False.elim ((by decide : (10 : Fin 17).val ≠ 16) impossible)
  let readQueue := (branched.setReg .q .rcx s.regs.rdi).setRip (site base 12)
  let addressed := ((readQueue.setFlags (Flags.add .q s.regs.rdi (BitVec.ofNat 64 (quota q))
    readQueue.flags)).setReg .q .rcx (queue s (quota q))).setRip (site base 13)
  let readStream := (addressed.setReg .q .rdx q.stream).setRip (site base 14)
  let written := { readStream with mem := completeMemory base s q, rip := site base 15 }
  have queueSP : readQueue.regs.rsp = tested.regs.rsp := rfl
  have addressedSP : addressed.regs.rsp = tested.regs.rsp := rfl
  have branchedSP : branched.regs.rsp = tested.regs.rsp := rfl
  have streamCX : readStream.regs.rcx = queue s (quota q) := rfl
  let finished := if q.fits then written else branched
  have stackTested : tested.regs.rsp = frame s := by rw [sameTest.2.1, atStack]
  have memoryTested : tested.mem = allocated base s q := sameTest.1.trans memory
  have gotQueue : tested.mem.readSize .q (frame s + 56#64) = s.regs.rdi := by
    rw [memoryTested, frame_offset s 56, allocated_read e 64 (by decide) (.inr (by decide))]
    exact saved_queue base s q
  have gotStream : tested.mem.readSize .q (frame s + 64#64) = q.stream := by
    rw [memoryTested, frame_offset s 64, allocated_read e 72 (by decide) (.inr (by decide))]
    exact saved_stream base s q
  have stableReads (fits : q.fits) :
      Retires base (returnTrace base s q |>.drop 2 |>.take 4) branched written := by
    have here : branched.rip = site base 11 := by simp [branched, fits, Cpu.setRip]
    have good : HasImage base branched.mem := sameTest.1 ▸ tCode
    have alive : branched.ms = none := sameTest.2.2.1.trans live
    have gotOffset : tested.mem.readSize .q (frame s + 48#64) = BitVec.ofNat 64 (quota q) := by
      rw [memoryTested, frame_offset s 48]
      exact allocated_offset e fits
    have readQueueStep : Step base branched readQueue (site base 11, [(false, slot s 64, 8)]) := by
      apply checked_at 11 good alive here
      · change load branched .rcx (tested.regs.rsp + 56#64) 5 = _
        have word : branched.mem.readSize .q (tested.regs.rsp + 56#64) = s.regs.rdi :=
          stackTested.symm ▸ gotQueue
        simp only [load, word, here, readQueue]
        exact congrArg (fun pc => (branched.setReg .q .rcx s.regs.rdi).setRip pc) (pc_suffix base 11 12 5 rfl)
      · simp [show (11 : Fin 17).val = 11 by rfl, observed, instructions, sites, setup, finish,
          QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
          List.getElem_cons_succ, List.getElem_cons_zero, here, branchedSP, stackTested, frame_offset s 56]
      · intro impossible; exact False.elim ((by decide : (11 : Fin 17).val ≠ 8) impossible)
      · intro impossible; exact False.elim ((by decide : (11 : Fin 17).val ≠ 16) impossible)
    have readOffsetStep : Step base readQueue addressed (site base 12, [(false, slot s 56, 8)]) := by
      apply checked_at (s := readQueue) 12 good alive rfl
      · change ((readQueue.setFlags (Flags.add .q s.regs.rdi
          (tested.mem.readSize .q (tested.regs.rsp + 48#64)) readQueue.flags)).setReg .q .rcx
           (s.regs.rdi + tested.mem.readSize .q (tested.regs.rsp + 48#64))).setRip
             (site base 12 + 5#64) = _
        rw [stackTested, gotOffset]
        simp [addressed, queue, pc_suffix base 12 13 5 rfl] <;> rfl
      · simp [show (12 : Fin 17).val = 12 by rfl, observed, instructions, sites, setup, finish,
          QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
          List.getElem_cons_succ, List.getElem_cons_zero, show readQueue.rip = site base 12 from rfl, queueSP, stackTested, frame_offset s 48]
      · intro impossible; exact False.elim ((by decide : (12 : Fin 17).val ≠ 8) impossible)
      · intro impossible; exact False.elim ((by decide : (12 : Fin 17).val ≠ 16) impossible)
    have readStreamStep : Step base addressed readStream (site base 13, [(false, slot s 72, 8)]) := by
      apply checked_at (s := addressed) 13 good alive rfl
      · change load addressed .rdx (tested.regs.rsp + 64#64) 5 = _
        have word : addressed.mem.readSize .q (tested.regs.rsp + 64#64) = q.stream :=
          stackTested.symm ▸ gotStream
        simp only [load, word, readStream, show addressed.rip = site base 13 from rfl,
          pc_suffix base 13 14 5 rfl]
        exact congrArg (fun pc => (addressed.setReg .q .rdx q.stream).setRip pc) (pc_suffix base 13 14 5 rfl)
      · simp [show (13 : Fin 17).val = 13 by rfl, observed, instructions, sites, setup, finish,
          QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
          List.getElem_cons_succ, List.getElem_cons_zero, show addressed.rip = site base 13 from rfl, addressedSP, stackTested, frame_offset s 64]
      · intro impossible; exact False.elim ((by decide : (13 : Fin 17).val ≠ 8) impossible)
      · intro impossible; exact False.elim ((by decide : (13 : Fin 17).val ≠ 16) impossible)
    have addr : queue s (quota q) + 16#64 = handleAddress s q := by
      simp only [handleAddress, queue, BitVec.ofNat_add, BitVec.add_assoc]
    have storeStep : Step base readStream written (site base 14, [(true, handleAddress s q, 8)]) := by
      apply checked_at (s := readStream) 14 good alive rfl
      · change store readStream (queue s (quota q) + 16#64) q.stream 4 = _
        rw [addr]
        simp [store, written, completeMemory, fits, show readStream.mem = tested.mem from rfl,
          memoryTested, show readStream.rip = site base 14 from rfl, pc_suffix base 14 15 4 rfl, Cpu.setRip]
      · simp [show (14 : Fin 17).val = 14 by rfl, observed, instructions, sites, setup, finish,
          QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
          List.getElem_cons_succ, List.getElem_cons_zero, show readStream.rip = site base 14 from rfl, streamCX, addr]
      · intro impossible; exact False.elim ((by decide : (14 : Fin 17).val ≠ 8) impossible)
      · intro impossible; exact False.elim ((by decide : (14 : Fin 17).val ≠ 16) impossible)
    simp only [returnTrace, fits, if_true]
    exact .next readQueueStep (.next readOffsetStep (.next readStreamStep (.next storeStep (.done _))))
  have middle : Retires base (returnTrace base s q |>.take (if q.fits then 6 else 2)) t finished := by
    by_cases fits : q.fits
    · have run := stableReads fits
      simp only [returnTrace, fits, if_true] at run ⊢
      simpa [finished, fits] using Retires.next testStep (.next branchStep run)
    · simp only [returnTrace, fits, if_false]
      simpa [finished, fits] using Retires.next testStep (.next branchStep (.done branched))
  have fproj : finished.rip = site base 15 ∧ finished.regs.rsp = frame s ∧ finished.ms = none ∧
      finished.mem = completeMemory base s q ∧ finished.regs.rax = status q ∧
      ambient finished = ambient t ∧ finished.oracle.bits = t.oracle.bits ∧
      ∀ r : GPR, r ∉ [GPR.rdx, .rcx, .rsp] → finished.regs.get r = t.regs.get r := by
    by_cases fits : q.fits
    · simp only [finished, if_pos fits]
      refine ⟨rfl, stackTested, sameTest.2.2.1.trans live, rfl, actual, rfl, rfl, ?_⟩
      intro r apart
      cases r <;> simp_all [finished, fits, written, readStream, addressed, readQueue, branched,
        Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.get, Regs.set]
    · refine ⟨by simp [finished, branched, fits, Cpu.setRip], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [finished, branched, fits, Cpu.setRip, completeMemory, sameTest, atStack, live, memory, actual, ambient, tested, effect, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  let popped := effect 15 finished
  have poppedStack : popped.regs.rsp = s.regs.rsp := by
    change finished.regs.rsp + 72#64 = _
    rw [fproj.2.1]
    exact BitVec.sub_add_cancel _ _
  have poppedPC : popped.rip = site base 16 := by
    change finished.rip + 4#64 = _
    rw [fproj.1, pc_suffix base 15 16 4 rfl]
  have adjust : Step base finished popped (site base 15, []) := by
    apply checked_at 15 (fproj.2.2.2.1 ▸ complete_loaded e) fproj.2.2.1 fproj.1 rfl
    · change (finished.rip, []) = _
      rw [fproj.1]
    · intro impossible; exact False.elim ((by decide : (15 : Fin 17).val ≠ 8) impossible)
    · intro impossible; exact False.elim ((by decide : (15 : Fin 17).val ≠ 16) impossible)
  have top : popped.mem.readSize .q popped.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [poppedStack, show popped.mem = finished.mem from rfl, fproj.2.2.2.1]
    exact complete_return e
  let final := effect 16 popped
  have returnStep : Step base popped final (site base 16, [(false, s.regs.rsp, 8)]) := by
    apply checked_at (s := popped) 16 (fproj.2.2.2.1 ▸ complete_loaded e) fproj.2.2.1 poppedPC rfl
    · simp [show (16 : Fin 17).val = 16 by rfl, observed, instructions, sites, setup, finish,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero, poppedPC, poppedStack]
    · intro impossible; exact False.elim ((by decide : (16 : Fin 17).val ≠ 8) impossible)
    · intro _
      rw [top]
      exact e.returnCanonical
  have trace :
      (returnTrace base s q |>.take (if q.fits then 6 else 2)) ++
        [(site base 15, []), (site base 16, [(false, s.regs.rsp, 8)])] = returnTrace base s q := by
    by_cases fits : q.fits <;> simp [returnTrace, fits]
  refine ⟨final, trace ▸ append middle (.next adjust (.next returnStep (.done _))), top,
    congrArg (· + 8#64) poppedStack, fproj.2.2.1, fproj.2.2.2.2.1, fproj.2.2.2.1,
    fproj.2.2.2.2.2.1, fproj.2.2.2.2.2.2.1, ?_⟩
  intro reg neq
  have last := fproj.2.2.2.2.2.2.2 reg neq
  cases reg <;> simp_all [final, popped, effect, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.set, Regs.get]

end Libp2p.QReset.X86_64
