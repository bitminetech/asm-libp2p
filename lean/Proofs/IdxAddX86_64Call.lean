import Proofs.IdxAddX86_64Setup
import Proofs.IdxAddX86_64Loop

namespace Libp2p.IdxAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def startSites := (initSites ++ roundsSites 64) ++ [14]
def endSites : List Nat := [22,23,24]

theorem toProbe {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells} {y : Val}
    (entry : Boundary rights base s q cells) (inv : Partial base s q t y q.home 0) :
    Located rights base t [14] ∧ Invariant base s q (roll t [14]) q.home ∧
    eventPath t [14] = [plain base 47 3] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Located, offsets, permits, inv.pc, inv.live, inv.mem, entry.codeImage]
  · constructor <;> simp [roll, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, inv.live, inv.pc, inv.mem, inv.index, inv.entry, inv.stack, inv.rem, inv.slots,
      BitVec.add_assoc, entryValue entry.valid]
  · simp [eventPath, observationAt, plain, inv.pc, instructions, sites]

theorem setup {rights : Rights} {base : Val} {s : Cpu} {q : Request} {cells : Cells}
    (entry : Boundary rights base s q cells) :
    Located rights base s startSites ∧ Invariant base s q (roll s startSites) q.home ∧
    eventPath s startSites = (setupTrace base s.regs.rsi ++ roundsTrace base 64) ++ [plain base 47 3] := by
  obtain ⟨loc, ⟨_, part⟩, trace⟩ := setupRounds entry
  obtain ⟨ok, inv, observed⟩ := toProbe entry part
  rw [startSites, roll_append, eventPath_append, trace, observed]
  exact ⟨loc.append ok, inv, rfl⟩

theorem expected_eq (s : Cpu) (q : Request) (cells : Cells) :
    expected s q cells = s.mem.writeSize .d (output s q cells) (q.value.setWidth 64) := by
  simp [expected, reference]

theorem finish {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    (entry : Boundary rights base s q cells) (inv : Exit base s q t (target q cells)) :
    let final := roll t endSites
    Located rights base t endSites ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
    final.mem = expected s q cells ∧ eventPath t endSites = exitTrace base (output s q cells) s.regs.rsp := by
  have bound := entry.valid.search.last.2.1
  have separate := entry.separate _ bound
  have code : ImageLoaded base (expected s q cells) := by
    unfold ImageLoaded
    rw [← entry.codeImage, expected_eq]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    apply patchOutside
    intro overlaps
    exact (separate _ overlaps).1 ⟨i, List.mem_range.mp inside, rfl⟩
  have link : (expected s q cells).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [expected_eq]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact patchOutside _ _ _ _ (fun overlaps => (separate _ overlaps).2.2 ⟨i, hi, rfl⟩)
  have write := entry.writeIndex _ bound
  have ptr : s.regs.rdi + BitVec.ofNat 64 (target q cells) * 4#64 = output s q cells := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [endSites, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions,
      sites, exitTrace, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, zero,
      Regs.set, Value.writeView, inv.pc, inv.live, inv.mem, inv.index, inv.stack, inv.cursor,
      inv.value, ptr, widened, ← expected_eq, code, link, entry.canonicalRet, entry.codeImage,
      entry.readReturn, BitVec.add_assoc, show Value.trunc .d 0#64 = 0#64 from by decide]
  exact write

def callSites (q : Request) (cells : Cells) :=
  startSites ++ (probeSites q.slots (visits q cells) ++ endSites)

theorem call_size (q : Request) (cells : Cells) :
    (callSites q cells).length ≤ 7 * q.slots + 585 := by
  have length (n : Nat) : (roundsSites n).length = 9 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [roundsSites, List.length_append, ih]; change 9 + _ = _; omega
  have bound (path : List Nat) : (probeSites q.slots path).length ≤ 7 * path.length := by
    induction path with
    | nil => simp [probeSites]
    | cons i rest ih =>
      have n : (nextSites q.slots i).length ≤ 5 := by unfold nextSites; split <;> decide
      rw [probeSites]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have h := bound (visits q cells)
  have l := visits_length q cells
  simp only [callSites, initSites, startSites, endSites, List.length_append, length, List.length_cons, List.length_nil]
  omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request} {cells : Cells}
    (entry : Boundary rights base s q cells) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q cells) final ∧
      (events base s q cells).length ≤ 7 * q.slots + 585 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      final.mem = expected s q cells := by
  obtain ⟨init, inv, first⟩ := setup entry
  obtain ⟨loop, exit, middle⟩ := scan entry inv entry.valid.search
  obtain ⟨endLoc, pc, status, live, stack, memory, last⟩ := finish entry exit
  have ready : Located rights base s (callSites q cells) := init.append (loop.append endLoc)
  have returns : (roll s (callSites q cells)).rip = s.mem.readSize .q s.regs.rsp := by
    rw [callSites, roll_append, roll_append]
    exact pc
  have observed : eventPath s (callSites q cells) = events base s q cells := by
    rw [callSites, eventPath_append, eventPath_append, first, middle, last]
    simp only [events, publicTrace, output, List.append_assoc]
  have run := ready.firstReturn entry.code returns entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, ?_, ?_, ?_, ready.preserved, ?_⟩
  · rw [← observed, eventPath_length]
    exact call_size q cells
  all_goals rw [callSites, roll_append, roll_append]; assumption

end Libp2p.IdxAdd.X86_64
