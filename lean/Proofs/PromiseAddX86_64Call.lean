import Proofs.PromiseAddX86_64Loop
import Requirements.PromiseAddX86_64Equal

namespace Libp2p.PromiseAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

def callSites (q : Request) := [0,1] ++ loopSites (slots q)

theorem setup {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s [0,1] ∧ Invariant b s (roll s [0,1]) s.regs.rsi q.peers.length ∧
    eventPath s [0,1] = [plain b 0 5,plain b 5 7] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, BitVec.add_assoc,
      entry.codeImage, entry.entry, entry.live,
      entry.valid.2.2.2, capacity, free]
  all_goals rfl

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨tail, pc, result, live, sp, ready, finish, observed⟩ :=
    scan_table entry q.peers inv 0 (first _).symm
      (by rw [Nat.zero_add, entry.valid.2.2.2]) entry.table
  dsimp only [callSites, events, publicTrace, slots]
  rw [roll_append, eventPath_append, trace, observed]
  exact ⟨pre.append tail, pc, result, live, sp, ready, finish, rfl⟩

theorem call_size (q : Request) (v : Valid q) : (callSites q).length ≤ 8 * capacity + 25 := by
  have loop (flags : List Bool) : (loopSites flags).length ≤ 8*flags.length+23 := by
    induction flags with
    | nil => decide
    | cons flag rest ih =>
      cases flag <;> simp [loopSites, foundSites] <;> omega
  have h := loop (slots q)
  have len : (slots q).length = capacity := by simp [slots,v.2.2.2]
  rw [len] at h
  simp only [callSites, List.length_append, List.length_cons, List.length_nil]
  omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 8 * capacity + 25 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q entry.valid

end Libp2p.PromiseAdd.X86_64
