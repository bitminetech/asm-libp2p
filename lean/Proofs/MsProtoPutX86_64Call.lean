import Proofs.MsProtoPutX86_64Loop
import Requirements.MsProtoPutX86_64Equal

namespace Libp2p.MsProtoPut.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites (q : Request) : List Nat :=
  [0,1,2,3,4,5,6,7,8] ++ (if q.short then [] else [9,10,11,12]) ++ [13,14,15]
def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : Cpu) (q : Request) : Mem :=
  let p := s.regs.rdx
  let m := s.mem.write (p + 8) (BitVec.ofNat 8 q.length)
  let m' := if q.short then m else m.write (p + 9) 1
  m'.writeSize .q p (BitVec.ofNat 64 q.total)

theorem setup {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    eventPath s (headerSites q) = headerTrace b s.regs.rdi s.regs.rdx q := by
  have below (f : Flags) :
      Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 q.length) 128#64 f) = decide q.short := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq]; exact short_test entry.valid)
  have init : Ready b s q s.mem := ⟨entry.codeImage, rfl, entry.data, fun _ _ => rfl⟩
  have a8 : Region s.regs.rdx 144 (s.regs.rdx + 8#64) := ⟨8,by decide,rfl⟩
  have a9 : Region s.regs.rdx 144 (s.regs.rdx + 9#64) := ⟨9,by decide,rfl⟩
  have step1 := init.byte entry a8 (BitVec.ofNat 8 q.length)
  have step2 := step1.byte entry a9 1
  have grant1 := entry.write _ a8
  have grant2 := entry.write _ a9
  have h0 : rights.read (s.regs.rdi + 8#64) 8 := entry.readOffset
  have h1 : s.mem.readSize .q (s.regs.rdi + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have low : (BitVec.ofNat 64 q.length).truncate 8 = BitVec.ofNat 8 q.length := by
    simp [BitVec.truncate_eq_setWidth]
  by_cases h : q.short
  · have finish := step1.size entry (BitVec.ofNat 64 q.length + 1#64)
    have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 1#64 := total_short h
    have ptr : dest s.regs.rdx q = s.regs.rdx + 9#64 := by
      simp [dest, Request.width, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try apply Invariant.mk
    all_goals
      simp [headerSites, Located, offsets, permits, roll, eventPath, observationAt, instructions, sites,
        stepEffectWith, load, cmp, branch, plain, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.set,
        Value.writeView, entry.entry, entry.live, entry.codeImage, entry.readCount, h0, h1, low,
        entry.countWord, grant1, grant2, entry.writeCount, step1.code, step2.code, finish.code,
        header, headerTrace, length_word, h, below, -ShellSize.X86_64.condition_below,
        entry.branches.short, size, ptr, source, displacement, BitVec.add_assoc,
        show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide]
    all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact step1.code | exact step2.code
  · have finish := step2.size entry (BitVec.ofNat 64 q.length + 2#64)
    have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 2#64 := total_long h
    have ptr : dest s.regs.rdx q = s.regs.rdx + 10#64 := by
      simp [dest, Request.width, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try apply Invariant.mk
    all_goals
      simp [headerSites, Located, offsets, permits, roll, eventPath, observationAt, instructions, sites,
        stepEffectWith, load, cmp, branch, plain, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.set,
        Value.writeView, entry.entry, entry.live, entry.codeImage, entry.readCount, h0, h1, low,
        entry.countWord, grant1, grant2, entry.writeCount, step1.code, step2.code, finish.code,
        header, headerTrace, length_word, h, below, -ShellSize.X86_64.condition_below,
        entry.branches.short, size, ptr, source, displacement, BitVec.add_assoc,
        show Value.trunc .d 0#64 = 0#64 from by decide, show Value.trunc .d 1#64 = 1#64 from by decide]
    all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact step1.code | exact step2.code

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ Ready b s q f.mem ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre, inv, mem, trace⟩ := setup entry
  obtain ⟨tail, pc, result, live, sp, ready, finish, obs⟩ := copyBody entry inv (Nat.zero_add _)
  dsimp only [callSites, events, publicTrace]
  rw [roll_append, eventPath_append, trace, obs]
  refine ⟨pre.append tail, pc, result, live, sp, ready, ?_, rfl⟩
  rw [finish, mem, expected, ← layout_eq _ _ _ entry.valid]
  rfl

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 21 := by
  have loop (n : Nat) : (loopSites n).length = 6*n+5 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 6 + _ = _; omega
  unfold callSites headerSites
  split <;> simp only [List.length_append, loop, List.length_cons,
    List.length_nil] <;> omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 6 * q.count + 21 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.MsProtoPut.X86_64
