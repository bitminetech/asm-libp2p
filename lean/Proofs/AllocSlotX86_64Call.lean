import Proofs.AllocSlotX86_64Loop
import Requirements.AllocSlotX86_64Equal

namespace Libp2p.AllocSlot.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


def callSites (q : Request) := [0,1,2] ++ loopSites q (slots q)

theorem setup {rights : Rights} {b : Word} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s [0,1,2] ∧ Invariant b s (roll s [0,1,2]) (BitVec.ofNat 64 q.offset) q.heads.length q ∧
    eventPath s [0,1,2] = [⟨b,3,some (s.regs.rdi,8),none⟩, ⟨(b + 3),4,some ((s.regs.rdi+8),8),none⟩, ⟨(b + 7),4,some ((s.regs.rdi+16),8),none⟩] := by
  have r0 := entry.readInput 0 rfl (by decide)
  have r1 := entry.readInput 8 rfl (by decide)
  have r2 := entry.readInput 16 rfl (by decide)
  obtain ⟨a,c,d⟩ := entry.fields
  simp at r0 r1 r2 c d
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, entry.codeImage, BitVec.add_assoc,
    entry.entry,entry.live,r0,r1,r2,a,c,d]

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre,inv,trace⟩ := setup entry
  obtain ⟨tail,observed,⟨⟨pc,result,live,sp⟩,memory,ready⟩⟩ :=
    scan_table entry q.heads inv 0 (first _).symm (Nat.zero_add _) entry.table
  dsimp only [callSites,events,publicTrace,slots]
  rw [roll_append, eventPath_append, trace, observed]
  exact ⟨pre.append tail,pc,result,live,sp,ready,memory,rfl⟩

theorem call_size (q : Request) (v : Valid q) : (callSites q).length ≤ 11 * q.heads.length + 1270 := by
  have words (n : Nat) : (clearSites n).length = 6*n + 7 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [clearSites,ih];omega
  have loop (flags : List Bool) : (loopSites q flags).length ≤ 11*flags.length+1267 := by
    induction flags with
    | nil => simp [loopSites]
    | cons flag rest ih =>
      have limit := v.2.2.1
      cases flag <;> simp [loopSites,foundSites,words] <;> omega
  have h := loop (slots q)
  have len : (slots q).length = q.heads.length := by simp [slots]
  rw [len] at h
  simp only [callSites, List.length_append, List.length_cons, List.length_nil]
  omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 11 * q.heads.length + 1270 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q entry.valid

end Libp2p.AllocSlot.X86_64
