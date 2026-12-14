import Proofs.ShellEventX86_64Loop
import Requirements.ShellEventX86_64Equal

namespace Libp2p.ShellEvent.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def startSites : List Nat := [0,1,2,3,4,5,6,7,8]
def headerSites : List Nat := [9,10,11,12,13,14]
def callSites (q : Request) :=
  startSites ++ if Fits q then headerSites ++ loopSites q.words else [22,23]

structure Checked (b : Val) (s : Cpu) (q : Request) (t : Cpu) : Prop where
  pc : t.rip = b + (if Fits q then 29#64 else 73#64)
  live : t.ms = none
  mem : t.mem = s.mem
  state : t.regs.rdi = s.regs.rdi
  cursor : t.regs.r8 = BitVec.ofNat 64 q.cursor
  count : t.regs.rdx = BitVec.ofNat 64 q.count
  length : t.regs.rcx = BitVec.ofNat 64 q.length
  kind : t.regs.r9 = q.kind
  link : t.regs.rsp = s.regs.rsp

theorem setup {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s startSites ∧ Checked b s q (roll s startSites) ∧
    eventPath s startSites = checkTrace b s.regs.rdi s.regs.rsi := by
  have below (f : Flags) :
      Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 q.room) (BitVec.ofNat 64 q.length) f) =
        decide (¬Fits q) := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq,← room_test entry.valid, Nat.not_le])
  have h0 : rights.read (s.regs.rdi + 8#64) 8 := entry.readOffset
  have h1 : rights.read (s.regs.rdi + 16#64) 8 := entry.readCount
  have h2 : rights.read (s.regs.rsi + 8#64) 8 := entry.readKind
  have h3 : s.mem.readSize .q (s.regs.rdi + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have h4 : s.mem.readSize .q (s.regs.rdi + 16#64) = BitVec.ofNat 64 q.count := entry.countWord
  have h5 : s.mem.readSize .q (s.regs.rsi + 8#64) = q.kind := entry.kindWord
  refine ⟨?_, ?_, ?_⟩
  · simp [startSites, Located, offsets, permits, stepEffectWith, load, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Regs.set, cmp, entry.entry, entry.live, entry.codeImage, entry.readExtent,
      entry.readSize, h0,h1,h2, BitVec.add_assoc]
  · constructor <;> by_cases ok : Fits q <;>
      simp [startSites, roll, stepEffectWith, load, branch, cmp, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Regs.set, Value.writeView, entry.entry, entry.live, entry.extentWord, entry.sizeWord, h3,h4,h5,
        below, -ShellSize.X86_64.condition_below, entry.branches.failure, cursor_eq, room_eq entry.valid,
        ok, BitVec.add_assoc]
  · simp [startSites, eventPath, stepEffectWith, instructions, sites, observationAt, load, plain, cmp,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.set, entry.entry, checkTrace, BitVec.add_assoc]

def header (s : Cpu) (q : Request) : Mem :=
  let p := dest s.regs.rdi q
  let m := s.mem.writeSize .q (s.regs.rdi + 16) (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  (m.writeSize .q p (BitVec.ofNat 64 q.length)).writeSize .q (p+8) q.kind

theorem reserve {rights : Rights} {b : Val} {s t : Cpu} {q : Request} (entry : Boundary rights b s q)
    (ok : Fits q) (c : Checked b s q t) :
    Located rights b t headerSites ∧ Invariant b s q (roll t headerSites) 0 ∧
    (roll t headerSites).mem = header s q ∧
    eventPath t headerSites = headerTrace b s.regs.rdi (dest s.regs.rdi q) := by
  have init : Ready b s s.mem := ⟨entry.codeImage,rfl⟩
  have step1 := init.patch entry ok .count (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  have step2 := step1.patch entry ok .size (BitVec.ofNat 64 q.length)
  have step3 := step2.patch entry ok .kind q.kind
  have addr : BitVec.ofNat 64 q.cursor + s.regs.rdi = dest s.regs.rdi q := BitVec.add_comm _ _
  have d : displacement 0 = 16#64 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, Located, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, offsets, permits, instructions, sites, header, roll, eventPath, observationAt,
      plain, headerTrace, c.pc, c.live, c.state, c.link, c.mem, c.length, c.kind, c.count, c.cursor,
      addr, entry.codeImage, ok, d, BitVec.add_assoc, show Value.trunc .d 16#64 = 16#64 from by decide]
  · exact ⟨entry.write ok _ .count, entry.write ok _ .size, step1.code,
      entry.write ok _ .kind, step2.code, step3.code⟩
  · exact step3

theorem call_execution {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    let path := callSites q
    let f := roll s path
    Located rights b s path ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = status q ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ f.mem = expected s q ∧
      eventPath s path = events b s q := by
  obtain ⟨pre, checked, first⟩ := setup entry
  dsimp only [callSites, events, publicTrace]
  rw [roll_append, eventPath_append, first]
  by_cases ok : Fits q
  · obtain ⟨head, inv, mem, trace⟩ := reserve entry ok checked
    obtain ⟨tail, pc, result, live, sp, finish, obs⟩ := clear entry ok inv (Nat.zero_add _)
    rw [if_pos ok, if_pos ok, roll_append, eventPath_append, trace, obs, finish, mem]
    exact ⟨pre.append (head.append tail), pc, by simpa only [status, if_pos ok] using result, live, sp,
      by rw [expected, appendRecord, if_pos ok, count_eq ok]; rfl, rfl⟩
  · rw [if_neg ok, if_neg ok]
    refine ⟨pre.append ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions,
      sites, stepEffectWith, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set, Value.writeView, checked.pc,
      checked.mem, checked.live, checked.link, entry.codeImage, entry.canonicalRet, entry.readReturn,
      status, expected, appendRecord, ok, BitVec.add_assoc, show Value.trunc .d 1#64 = 1#64 from by decide]

theorem call_size (q : Request) : (callSites q).length ≤ 5 * q.words + 19 := by
  have loop (n : Nat) : (loopSites n).length = 5*n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 5 + _ = _; omega
  unfold callSites
  split <;> simp only [List.length_append, startSites, headerSites, loop, List.length_cons,
    List.length_nil] <;> omega

theorem call {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (entry : Boundary rights base s q) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s (events base s q) final ∧
      (events base s q).length ≤ 5 * q.words + 19 ∧
      final.regs.rax = status q ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.ShellEvent.X86_64
