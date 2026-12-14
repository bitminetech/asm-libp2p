import Proofs.MuxFindX86_64Loop
import Requirements.MuxFindX86_64Equal

namespace Libp2p.MuxFind.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites : List Nat := [0,1,2,3]
def exitSites : List Nat := [18,19,20]
def callSites (q : Request) := headerSites ++ loopSites q q.chain ++ exitSites

theorem setup {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s headerSites ∧ Invariant b s q (roll s headerSites) q.chain ∧
    eventPath s headerSites = headerTrace b s.regs.rdi s.regs.rsi := by
  obtain ⟨table,_,head,id,side,_⟩ := entry.data
  have t := entry.table
  have i := entry.id
  have a := entry.side
  simp at t i a
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [headerSites, headerTrace, Located, offsets, permits, roll, eventPath,
    observationAt, plain, instructions, sites, stepEffectWith, load, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.writeView, entry.entry, entry.live, entry.codeImage,
    table, head, id, side, t, entry.head, i, a, BitVec.add_assoc]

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
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨steps, found, obs⟩ := traverse entry inv (fun _ h => h) entry.data.2.2.2.2.2
  obtain ⟨post, pc, result, live, sp, ready, mem, last⟩ := finish entry found
  dsimp only [callSites, events, publicTrace]
  rw [List.append_assoc,roll_append,roll_append,eventPath_append,eventPath_append,trace,obs,last,
    List.append_assoc]
  exact ⟨pre.append (steps.append post),pc,result,live,sp,ready,mem,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ 13 * q.chain.length + 10 := by
  have h : (loopSites q q.chain).length ≤ 13 * q.chain.length + 3 :=
    scan_bound 0 q [4,5,17] (fun _ => [4,5,6,7,8,9,10]) (fun _ => [11,12,13,14])
      (fun _ => [15,16]) 13 (fun _ => Nat.le_refl _) q.chain
  simp only [callSites,headerSites,exitSites,List.length_append,List.length_cons,List.length_nil]
  omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 13 * q.chain.length + 10 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.MuxFind.X86_64
