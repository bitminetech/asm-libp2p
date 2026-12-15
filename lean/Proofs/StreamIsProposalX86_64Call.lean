import Proofs.StreamIsProposalX86_64Bytes
import Proofs.StreamIsProposalBounds
import Requirements.StreamIsProposalX86_64Equal

namespace Libp2p.StreamIsProposal.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def exitSites : List Nat := [19, 20, 21]
def checked (q : Request) := if q.entry.length = q.count then [9] ++ byteSites (name q) q.entry.name else []
def verdict (q : Request) : List Nat := if q.entry.name = name q then [] else [18]
def callSites (q : Request) := (headerSites ++ (checked q ++ verdict q)) ++ exitSites

theorem acceptedLength {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q)
    (len : q.entry.length = q.count) :
    Located rights b s (headerSites ++ [9]) ∧ BytesAt b s q (roll s (headerSites ++ [9])) 0 ∧
    eventPath s (headerSites ++ [9]) = headerTrace b (s.regs.rdi) (s.regs.rsi) ++ [plain b 31 2] := by
  obtain ⟨length,head,skip,_,_⟩ := entry.data
  have n := entry.skip
  simp at n
  have eq : BitVec.ofNat 64 q.entry.length = BitVec.ofNat 64 q.count := by
    rw [eq_word (by have := length_bound entry.valid; omega) (by have := count_bound entry.valid; omega)]
    exact len
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals simp [headerSites, headerTrace, proposal, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, length, head, skip,
    count_eq, n, entry.length, entry.head, entry.entry, entry.live, show Value.trunc .d 1#64 = 1#64 from by decide, eq, len]

theorem rejectedLength {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q)
    (len : q.entry.length ≠ q.count) :
    Located rights b s headerSites ∧ Miss b s (roll s headerSites) ∧
    eventPath s headerSites = headerTrace b (s.regs.rdi) (s.regs.rsi) := by
  obtain ⟨length,head,skip,_,_⟩ := entry.data
  have n := entry.skip
  simp at n
  have eq : BitVec.ofNat 64 q.entry.length ≠ BitVec.ofNat 64 q.count := by
    rw [ne_eq, eq_word (by have := length_bound entry.valid; omega) (by have := count_bound entry.valid; omega)]
    exact len
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Miss.mk
  all_goals simp [headerSites, headerTrace, proposal, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, length, head, skip,
    count_eq, n, entry.length, entry.head, entry.entry, entry.live, show Value.trunc .d 1#64 = 1#64 from by decide, eq, len]

theorem mismatch {rights : Rights} {b : Word} {s t : Cpu} {q : Request}
    (entry : Boundary rights b s q) (inv : Miss b s t) :
    Located rights b t [18] ∧ Found b s 0 (roll t [18]) ∧
    eventPath t [18] = [plain b 58 2] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, inv.pc, inv.live, inv.mem, inv.out, inv.stack]

theorem compare_execution {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := headerSites ++ (checked q ++ verdict q)
    Located rights b s path ∧ Found b s (reference q) (roll s path) ∧
    eventPath s path = headerTrace b (s.regs.rdi) (s.regs.rsi) ++ compareTrace b (proposal (s.regs.rsi) q) (s.regs.rdi) q := by
  dsimp only
  by_cases len : q.entry.length = q.count
  · obtain ⟨start, inv, pre⟩ := acceptedLength entry len
    obtain ⟨_, _, _, left, right⟩ := entry.data
    obtain ⟨run, result, obs⟩ := bytes (xs := name q) (ys := q.entry.name) entry inv len.symm
      (by simp) (by simp [len]) (by simpa using left) (by simpa using right)
    simp only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at obs
    have subrun := start.append run
    by_cases hit : q.entry.name = name q
    · rw [if_pos hit.symm] at result
      simp only [checked,verdict,compareTrace,reference,if_pos len,if_pos hit,List.append_nil,
        ← List.append_assoc]
      refine ⟨subrun, by rw [roll_append]; exact result, ?_⟩
      rw [eventPath_append,pre,obs]
      rfl
    · rw [if_neg (Ne.symm hit)] at result
      obtain ⟨endRun, final, tail⟩ := mismatch entry result
      simp only [checked,verdict,compareTrace,reference,if_pos len,if_neg hit,← List.append_assoc]
      rw [roll_append,roll_append,eventPath_append,eventPath_append,pre,obs,roll_append s (headerSites ++ [9]) (byteSites (name q) q.entry.name),tail]
      refine ⟨subrun.append ?_,final,rfl⟩
      rw [roll_append]
      exact endRun
  · have miss : q.entry.name ≠ name q := fun h => len (by simpa using congrArg List.length h)
    obtain ⟨start, inv, pre⟩ := rejectedLength entry len
    obtain ⟨endRun, final, tail⟩ := mismatch entry inv
    simp only [checked,verdict,compareTrace,reference,if_neg len,if_neg miss,List.nil_append]
    rw [roll_append,eventPath_append,pre,tail]
    exact ⟨start.append endRun,final,rfl⟩

theorem finish {rights : Rights} {b : Word} {s t : Cpu} {q : Request} (entry : Boundary rights b s q)
    (found : Found b s (reference q) t) :
    let f := roll t exitSites
    Located rights b t exitSites ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath t exitSites = exitTrace b s.regs.rdx s.regs.rsp := by
  have initial : Ready b s q s.mem := ⟨entry.codeImage,rfl,fun _ _ => rfl⟩
  have final := initial.size entry (reference q)
  simp [exitSites, exitTrace, Located, offsets, permits, roll, eventPath, observationAt, plain,
    instructions, sites, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    zero, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth, found.pc, found.live,
    found.stack, found.out, found.mem, found.valueAt, expected, entry.codeImage, entry.write,
    final, final.code, final.link, entry.canonicalRet, entry.readReturn, widened, BitVec.add_assoc,
    show Value.trunc .d 0#64 = 0#64 from by decide]

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre, found, trace⟩ := compare_execution entry
  obtain ⟨post, pc, result, live, sp, ready, mem, last⟩ := finish entry found
  dsimp only [callSites, events, publicTrace]
  rw [roll_append,eventPath_append,trace,last]
  exact ⟨pre.append post,pc,result,live,sp,ready,mem,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ 10 * q.count + 24 := by
  have h := comparison_bound [10, 11] (fun _ _ => [12, 13, 14, 15]) [16, 17] 10
    (fun _ _ => by simp) 0 0 (name q) q.entry.name
  rw [name_length] at h
  change (byteSites (name q) q.entry.name).length ≤ 10 * q.count + 2 at h
  unfold callSites checked verdict
  split <;> split <;> simp only [headerSites,exitSites,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 10 * q.count + 24 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.StreamIsProposal.X86_64
