import Proofs.OutDropX86_64Steps
import Proofs.OutDropX86_64Properties

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)


set_option maxRecDepth 12000
set_option maxHeartbeats 900000

open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

private theorem afterBranch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (running : s.ms = none) (cc : Cc) (d : Val) :
    RelatedPatch (branch s cc d) (branch t cc d) a b := by
  rw [rel.1]
  simp only [branch, Cpu.setRipChecked]
  split
  · split
    · exact ⟨rfl, rel.2⟩
    · simp only [Cpu.halt, running]
      exact ⟨rfl, rel.2⟩
  · exact ⟨rfl, rel.2⟩

private theorem locally_read_same {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (p : Val)
    (disjoint : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
    m.readSize .q p = s.mem.readSize .q p := by
  apply may_readN
  intro j hj
  rw [memory, Mem.read_write_ne _ _ _ _ (disjoint j hj)]


private theorem branch_state (s : Cpu) (running : s.ms = none) (disp : Val) :
    step ⟨.call (.rel disp), 5⟩ s =
    if canonical (s.rip + 5#64 + disp) then
      { s with
        rip := s.rip + 5#64 + disp
        regs := {s.regs with rsp := s.regs.rsp - 8#64}
        mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) }
    else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Value.writeView]


private theorem peer_call {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (disp : Val)
    (away : ∀ j < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    RelatedPatch (step ⟨.call (.rel disp), 5⟩ s) (step ⟨.call (.rel disp), 5⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, branch_state s running, branch_state {s with mem} running]
  change RelatedPatch (if canonical (s.rip + 5#64 + disp) then _ else _)
    (if canonical (s.rip + 5#64 + disp) then _ else _) a b
  split
  · exact ⟨rfl, writeN_commute bytes _ _ _ away⟩
  · simp only [RelatedPatch, Cpu.halt, running]
    exact ⟨True.intro, bytes⟩


private theorem peer_return {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, VarintLength.X86_64.return_mem_change s mem running (locally_read_same bytes _ away)]
  refine ⟨rfl, ?_⟩
  have unchanged : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  change ReadEq mem ((step ⟨.ret, 1⟩ s).mem.write a b)
  rw [unchanged]
  exact bytes


set_option maxHeartbeats 3500000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (run : s.ms = none) (i : Fin 29)
    (safe : Copy.X86_64.Spares (a,b) (observe s instructions[i.val]!)) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  have trun : t.ms = none := (congrArg Cpu.ms rel.1).trans run
  have same (p : Val) (away : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
      t.mem.readSize .q p = s.mem.readSize .q p := by
    apply may_readN
    intro j hj
    rw [rel.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change RelatedPatch (step instructions[0]! s) (step instructions[0]! t) a b
    rw [instructionEffect0 s run, instructionEffect0 t trun]
    have away : ∀ k < 8, s.regs.rdi + BitVec.ofNat 64 k ≠ a := by
      have h := safe.1 (s.regs.rdi + 0#64 + 0#64) 8 rfl
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rdi) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[1]! s) (step instructions[1]! t) a b
    rw [instructionEffect1 s run, instructionEffect1 t trun]
    have away : ∀ k < 8, s.regs.rsi + BitVec.ofNat 64 k ≠ a := by
      have h := safe.1 (s.regs.rsi + 0#64 + 0#64) 8 rfl
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsi) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[2]! s) (step instructions[2]! t) a b
    rw [instructionEffect2 s run, instructionEffect2 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[3]! s) (step instructions[3]! t) a b
    rw [instructionEffect3 s run, instructionEffect3 t trun]
    exact afterBranch rel run .a 107
  · change RelatedPatch (step instructions[4]! s) (step instructions[4]! t) a b
    rw [instructionEffect4 s run, instructionEffect4 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[5]! s) (step instructions[5]! t) a b
    rw [instructionEffect5 s run, instructionEffect5 t trun]
    exact afterBranch rel run .a 102
  · change RelatedPatch (step instructions[6]! s) (step instructions[6]! t) a b
    rw [instructionEffect6 s run, instructionEffect6 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[7]! s) (step instructions[7]! t) a b
    rw [instructionEffect7 s run, instructionEffect7 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[8]! s) (step instructions[8]! t) a b
    rw [instructionEffect8 s run, instructionEffect8 t trun]
    have away : ∀ k < 8, s.regs.rsp + 56 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 56#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 56) s.regs.rsi 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[9]! s) (step instructions[9]! t) a b
    rw [instructionEffect9 s run, instructionEffect9 t trun]
    have away : ∀ k < 8, s.regs.rsp + 64 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 64#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 64) s.regs.r9 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[10]! s) (step instructions[10]! t) a b
    rw [instructionEffect10 s run, instructionEffect10 t trun]
    have away : ∀ k < 8, s.regs.rsp + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 0#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp) 1 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[11]! s) (step instructions[11]! t) a b
    rw [instructionEffect11 s run, instructionEffect11 t trun]
    have away : ∀ k < 8, s.regs.rsp + 8 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 8#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 8) 0 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[12]! s) (step instructions[12]! t) a b
    rw [instructionEffect12 s run, instructionEffect12 t trun]
    have away : ∀ k < 8, s.regs.rsp + 16 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 16#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 16) 768 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[13]! s) (step instructions[13]! t) a b
    rw [instructionEffect13 s run, instructionEffect13 t trun]
    have away : ∀ k < 8, s.regs.rsp + 24 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 24#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 24) s.regs.r8 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[14]! s) (step instructions[14]! t) a b
    rw [instructionEffect14 s run, instructionEffect14 t trun]
    have away : ∀ k < 8, s.regs.rsp + 32 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 32#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 32) 0 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[15]! s) (step instructions[15]! t) a b
    rw [instructionEffect15 s run, instructionEffect15 t trun]
    have away : ∀ k < 8, s.regs.rsp + 40 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.rsp + 0#64 + 40#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 40) s.regs.r9 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[16]! s) (step instructions[16]! t) a b
    rw [instructionEffect16 s run, instructionEffect16 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[17]! s) (step instructions[17]! t) a b
    rw [instructionEffect17 s run, instructionEffect17 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[18]! s) (step instructions[18]! t) a b
    rw [instructionEffect18 s run, instructionEffect18 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · exact peer_call rel run (-47987) (safe.2 _ _ rfl)
  · change RelatedPatch (step instructions[20]! s) (step instructions[20]! t) a b
    rw [instructionEffect20 s run, instructionEffect20 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[21]! s) (step instructions[21]! t) a b
    rw [instructionEffect21 s run, instructionEffect21 t trun]
    exact afterBranch rel run .ne 13
  · change RelatedPatch (step instructions[22]! s) (step instructions[22]! t) a b
    rw [instructionEffect22 s run, instructionEffect22 t trun]
    have away : ∀ k < 8, s.regs.rsp + 56 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.1 (s.regs.rsp + 0#64 + 56#64) 8 rfl
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsp + 56) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[23]! s) (step instructions[23]! t) a b
    rw [instructionEffect23 s run, instructionEffect23 t trun]
    have away : ∀ k < 8, s.regs.rsp + 64 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.1 (s.regs.rsp + 0#64 + 64#64) 8 rfl
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsp + 64) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[24]! s) (step instructions[24]! t) a b
    rw [instructionEffect24 s run, instructionEffect24 t trun]
    have away : ∀ k < 8, s.regs.r8 + BitVec.ofNat 64 k ≠ a := by
      have h := safe.2 (s.regs.r8 + 0#64 + 0#64) 8 rfl
      intro k hk
      simpa only [BitVec.add_zero] using (h k hk).symm
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.r8) s.regs.r9 8 (fun k hk => (away k hk).symm)⟩
  · change RelatedPatch (step instructions[25]! s) (step instructions[25]! t) a b
    rw [instructionEffect25 s run, instructionEffect25 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · exact peer_return rel run (safe.1 _ _ rfl)
  · change RelatedPatch (step instructions[27]! s) (step instructions[27]! t) a b
    rw [instructionEffect27 s run, instructionEffect27 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · exact peer_return rel run (safe.1 _ _ rfl)

private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

def CodeSafe (base a : Val) :=
  ¬ Span base image.length a ∧ ¬ Span (callee base) Copy.X86_64.image.length a

def Spared (event : VarintPut.X86_64.Observation) (a : Val) :=
  Copy.X86_64.Spares (a,0) event

private theorem observationMem (s : Cpu) (m : Mem) (inst : Instr) :
    observe {s with mem := m} inst = observe s inst := by
  unfold observe
  split
  · rfl
  · exact VarintPut.X86_64.observe_mem _ _ _

theorem Step.patch {base : Val} {s after patched : Cpu} {event : VarintPut.X86_64.Observation}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : Spared event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | wrapper i pc running fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have observed : observe patched instructions[i.val]! = observe s instructions[i.val]! := by
      rw [related.1, observationMem]
    refine ⟨step instructions[i.val]! patched, ?_, instruction_patch related running i data⟩
    rw [← observed]
    exact .wrapper i pc' running' fetched'
  | copy i pc running fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have outside : Copy.X86_64.SparesImage (callee base) (a,b) :=
      fun j hj eq => code.2 ⟨j,hj,eq.symm⟩
    have fetched' := (Copy.X86_64.fetch_patch (s := s) (t := patched) (w := (a,b)) related outside).trans fetched
    have observed : VarintPut.X86_64.observe patched Copy.X86_64.instructions[i.val]! =
        VarintPut.X86_64.observe s Copy.X86_64.instructions[i.val]! := by
      rw [related.1, VarintPut.X86_64.observe_mem]
    refine ⟨step Copy.X86_64.instructions[i.val]! patched, ?_,
      Copy.X86_64.stepPatch i related running data⟩
    rw [← observed]
    exact .copy i pc' running' fetched'

end Libp2p.OutDrop.X86_64
