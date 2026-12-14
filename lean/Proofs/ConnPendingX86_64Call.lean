import Proofs.ConnPendingX86_64Traversal
import Requirements.ConnPendingX86_64Equal

namespace Libp2p.ConnPending.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def exitSites : List Nat := [35,36,37]

theorem finish {rights : Rights} {b : Word} {s t : Cpu} {q : Request} (entry : Boundary rights b s q)
    (found : Found b s t (reference q)) :
    let f := roll t exitSites
    Located rights b t exitSites ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath t exitSites = exitTrace b s.regs.rdx s.regs.rsp := by
  have initial : Ready b s q s.mem := ⟨entry.codeImage,rfl,fun _ _ => rfl⟩
  have final := initial.size entry (reference q)
  simp [exitSites, exitTrace, Located, offsets, permits, roll, eventPath, observationAt, plain,
    instructions, sites, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    zero, Regs.set, Value.writeView, BitVec.truncate_eq_setWidth, found.pc, found.live,
    found.link, found.out, found.mem, found.valueAt, expected, entry.codeImage, entry.write,
    final, final.code, final.link, entry.canonicalRet, entry.readReturn, widened, BitVec.add_assoc,
    show Value.trunc .d 0#64 = 0#64 from by decide]

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    ∃ path,
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨_,⟨path,pre,rfl,trace⟩,found⟩ := walk entry
  obtain ⟨post, pc, result, live, sp, ready, mem, last⟩ := finish entry found
  refine ⟨path ++ exitSites,?_⟩
  dsimp only [events,publicTrace]
  rw [roll_append,eventPath_append,trace,last]
  exact ⟨pre.append post, pc, result, live, sp, ready, mem, rfl⟩

theorem call_size (b : Word) (s : Cpu) (q : Request) :
    (events b s q).length ≤ 25 * q.chain.length + 15 := by
  have h : (scan s.regs.rdi q (pieces b s.regs.rsi) q.chain).length ≤ 25 * q.chain.length + 3 :=
    scan_bound _ _ _ 25 (fun _ => Nat.le_refl _) _
  unfold events publicTrace pathTrace
  repeat' split
  all_goals simp only [startTrace,resetTrace,setupTrace,exitTrace,List.length_append,
    List.length_cons,List.length_nil] <;> omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 25 * q.chain.length + 15 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨_, ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  exact call_size base s q

end Libp2p.ConnPending.X86_64
