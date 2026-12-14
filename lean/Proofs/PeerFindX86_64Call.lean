import Requirements.PeerFindX86_64Call
import Proofs.ByteComparisonX86_64Equal

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation)

theorem Run.append {base : Val} {s t final : Cpu} {first tail : List Observation}
    (initial : Run base first s t) (suffix : Run base tail t final) :
    Run base (first ++ tail) s final := by
  induction initial with
  | done => exact suffix
  | wrapper i pc live loaded _ ih => exact .wrapper i pc live loaded (ih suffix)
  | comparator compare _ ih =>
    rw [List.append_assoc]
    exact .comparator compare (ih suffix)

def compareEntry (base : Val) (s : Cpu) : Cpu :=
  (s.push .q (resume base)).setRip (compareAt base)

theorem branch_to_comparator {base : Val} {s : Cpu}
    (pc : s.rip = base + 144#64) (live : s.ms = none)
    (image : HasImage base s.mem) (canonicalTarget : canonical (compareAt base) = true) :
    Run base [⟨base + 144, 5, none, some (s.regs.rsp - 8, 8)⟩] s (compareEntry base s) := by
  let index : Fin offsets.length := ⟨32, by decide⟩
  have atIndex : s.rip = base + BitVec.ofNat 64 offsets[index.val]! := pc
  have instruction : instructions[index.val]! = (⟨.call (.rel (-32117)), 5⟩ : Instr) := rfl
  have next : s.rip + 5#64 = resume base := by
    rw [pc, BitVec.add_assoc]
    rfl
  have effect : step instructions[index.val]! s = compareEntry base s := by
    rw [instruction]
    simp [step, Cpu.stopped, live, Op.lockIllegal, compareEntry, next]
    have target : resume base + 18446744073709519499#64 = compareAt base := call_target base
    rw [target, canonicalTarget]
    rfl
  have actual := Run.wrapper index atIndex live (fetch_site base s index image atIndex)
    (Run.done (step instructions[index.val]! s))
  rw [effect] at actual
  simpa only [instruction, observe, pc] using actual

set_option maxHeartbeats 1400000 in
theorem run_comparator {base : Val} {ready : Cpu}
    (entry : ByteComparison.X86_64.Entry (compareAt base) ready)
    (link : ByteComparison.X86_64.returnAddress ready = resume base)
    {same : Bool} (value : ByteComparison.X86_64.outcome ready = some same) :
    ∃ returned, Run base (ByteComparison.X86_64.trace (compareAt base) ready) ready returned ∧
      returned.rip = resume base ∧ returned.ms = none ∧ returned.regs.rsp = ready.regs.rsp + 8#64 ∧
      ByteEquality.X86_64.Saves ready returned ∧
      VarintLength.X86_64.ambient returned = VarintLength.X86_64.ambient ready ∧
      returned.regs.rax = 0#64 ∧
      returned.mem = ByteComparison.X86_64.resultMemory (compareAt base) ready (some same)
        (ByteComparison.X86_64.callsLeaf ready) ∧
      returned.mem.readSize .q ready.regs.rcx = ByteEquality.X86_64.resultValue same := by
  obtain ⟨returned, run, abi, memory, status, _⟩ := ByteComparison.X86_64.traced_invocation entry
  obtain ⟨returnPC, live, stack, saved, _⟩ := abi
  rw [value] at memory status
  have ret : Run base (ByteComparison.X86_64.trace (compareAt base) ready) ready returned := by
    have joined := Run.comparator run (Run.done returned)
    simpa using joined
  refine ⟨returned, ret, returnPC.trans link, live, stack, saved, run.ambient, ?_, memory, ?_⟩
  · simpa [ByteComparison.X86_64.statusWord] using status
  · rw [memory]
    let initialMemory := if ByteComparison.X86_64.callsLeaf ready then
      ByteComparison.X86_64.savedMemory (compareAt base) ready else ready.mem
    change (initialMemory.writeSize .q ready.regs.rcx (ByteEquality.X86_64.resultValue same)).readSize
      .q ready.regs.rcx = _
    exact readSize_writeSize_q _ _ _

#print axioms branch_to_comparator
#print axioms run_comparator

end Libp2p.PeerFind.X86_64
