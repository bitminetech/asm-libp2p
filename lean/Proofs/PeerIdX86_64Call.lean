import Proofs.PeerIdX86_64Loop
import Requirements.PeerIdX86_64Equal

namespace Libp2p.PeerId.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open Libp2p.VarintPut.X86_64 (Region)
def headerSites (_q : Request) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : Cpu) (q : Request) : Mem :=
  let p := s.regs.rdx
  let m := writeHeader Mem.write p (prefixBytes q) s.mem
  m.writeSize .q p (BitVec.ofNat 64 q.total)

theorem setup {rights : Rights} {b : Val} {s : Cpu} {q : Request} (entry : Boundary rights b s q) :
    Located rights b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    eventPath s (headerSites q) = headerTrace b s.regs.rdi s.regs.rdx q := by
  have init : Ready b s q s.mem := ⟨entry.codeImage, rfl, entry.data, fun _ _ => rfl⟩
  have a8 : Region s.regs.rdx 56 (s.regs.rdx + 8#64) := ⟨8,by decide,rfl⟩
  have step1 := init.byte entry a8 0#8
  have grant1 := entry.write _ a8
  have a9 : Region s.regs.rdx 56 (s.regs.rdx + 9#64) := ⟨9,by decide,rfl⟩
  have step2 := step1.byte entry a9 (BitVec.ofNat 8 (q.count + 4))
  have grant2 := entry.write _ a9
  have a10 : Region s.regs.rdx 56 (s.regs.rdx + 10#64) := ⟨10,by decide,rfl⟩
  have step3 := step2.byte entry a10 8#8
  have grant3 := entry.write _ a10
  have a11 : Region s.regs.rdx 56 (s.regs.rdx + 11#64) := ⟨11,by decide,rfl⟩
  have step4 := step3.byte entry a11 (BitVec.ofNat 8 q.kind)
  have grant4 := entry.write _ a11
  have a12 : Region s.regs.rdx 56 (s.regs.rdx + 12#64) := ⟨12,by decide,rfl⟩
  have step5 := step4.byte entry a12 18#8
  have grant5 := entry.write _ a12
  have a13 : Region s.regs.rdx 56 (s.regs.rdx + 13#64) := ⟨13,by decide,rfl⟩
  have step6 := step5.byte entry a13 (BitVec.ofNat 8 q.count)
  have grant6 := entry.write _ a13
  have h0 : rights.read (s.regs.rdi + 8#64) 8 := entry.readOffset
  have h1 : s.mem.readSize .q (s.regs.rdi + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have low (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
    simp [BitVec.truncate_eq_setWidth]
  have plus : BitVec.ofNat 64 q.count + 4#64 = BitVec.ofNat 64 (q.count + 4) := by
    rw [BitVec.ofNat_add]
  have kind := kind_eq entry.valid
  rw [BitVec.sub_eq_add_neg] at kind
  change BitVec.ofNat 64 q.count + 18446744073709551585#64 = BitVec.ofNat 64 q.kind at kind
  have finish := step6.size entry (BitVec.ofNat 64 q.count + 6#64)
  have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.count + 6#64 := by
    simp [Request.total, Request.width, Request.length, BitVec.ofNat_add]
  have ptr : dest s.regs.rdx q = s.regs.rdx + 14#64 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, headerTrace, Located, roll, instructions, header, prefixBytes, writeHeader,
      entry.readCount, entry.countWord, h0, h1, size, ptr, source, displacement, plus, low, kind,
      grant1, grant2, grant3, grant4, grant5, grant6, entry.writeCount, finish.code,
      step1.code, step2.code, step3.code, step4.code, step5.code, step6.code, BitVec.add_assoc,
      offsets, permits, eventPath, observationAt, sites, stepEffectWith, load, plain, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Regs.set, Value.writeView, entry.entry, entry.live, entry.codeImage,
      show Value.trunc .d 0#64 = 0#64 from by decide]
  exact finish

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

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 19 := by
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
      (events base s q).length ≤ 6 * q.count + 19 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      Ready base s q final.mem ∧ final.mem = expected s q := by
  obtain ⟨ready, pc, result, live, stack, frame, memory, observed⟩ := call_execution entry
  have run := ready.firstReturn entry.code pc entry.externalReturn
  rw [observed] at run
  refine ⟨_, run, ?_, result, live, stack, ready.preserved, frame, memory⟩
  rw [← observed, eventPath_length]
  exact call_size q

end Libp2p.PeerId.X86_64
