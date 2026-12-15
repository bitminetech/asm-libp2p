import Proofs.PeerReleaseX86_64Loop
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerRelease.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites (_q : Request) : List Nat :=
  [0, 1, 2]

def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : Cpu) (_q : Request) : Mem :=
  s.mem.writeSize .d (s.regs.rdx + 4) 0

theorem setup {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    eventPath s (headerSites q) = headerTrace b s.regs.rdi s.regs.rdx := by
  have init : Ready b s q s.mem := ⟨entry.codeImage, rfl, fun _ _ => rfl⟩
  have finish := init.state entry
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, headerTrace, Located, roll, instructions, header, entry.readCount,
      entry.countWord, displacement, cell_zero, entry.writeState, finish.code, BitVec.add_assoc,
      offsets, permits, eventPath, observationAt, sites, stepEffectWith, load, plain, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Regs.set, Value.writeView, entry.entry, entry.live, entry.codeImage,
      show Value.trunc .d 0#64 = 0#64 from by decide]
  all_goals repeat' first | apply And.intro | exact finish.code | exact finish | exact entry.writeState

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre, inv, mem, trace⟩ := setup entry
  obtain ⟨tail, pc, result, live, sp, ready, finish, obs⟩ := clearBody entry inv (Nat.zero_add _)
  dsimp only [callSites, events, publicTrace]
  rw [roll_append, eventPath_append, trace, obs]
  refine ⟨pre.append tail, pc, result, live, sp, ready, ?_, rfl⟩
  rw [finish, mem, expected]
  rfl

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 7 := by
  have loop (n : Nat) : (loopSites n).length = 6*n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 6 + _ = _; omega
  unfold callSites headerSites
  simp only [List.length_append, loop, List.length_cons,
    List.length_nil] <;> omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 6 * q.count + 7 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.PeerRelease.X86_64
