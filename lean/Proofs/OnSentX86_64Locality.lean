import Proofs.OnSentX86_64Steps
import Proofs.ConnX86_64Schedule

namespace Libp2p.OnSent.X86_64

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

set_option maxHeartbeats 3500000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (run : s.ms = none) (i : Fin 22)
    (safe : PeerSafe (Conn.X86_64.observation s instructions[i.val]!) a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  have trun : t.ms = none := (congrArg Cpu.ms rel.1).trans run
  have same (p : Val) (away : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
      t.mem.readSize .q p = s.mem.readSize .q p := by
    apply may_readN
    intro j hj
    rw [rel.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change RelatedPatch (step instructions[0]! s) (step instructions[0]! t) a b
    rw [instructionEffect0 s run, instructionEffect0 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[1]! s) (step instructions[1]! t) a b
    rw [instructionEffect1 s run, instructionEffect1 t trun]
    have away : ∀ j < 8, s.regs.rsp + 32 + BitVec.ofNat 64 j ≠ a := by
      have h := safe true (s.regs.rsp + 0#64 + 32#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 32) s.regs.rdi 8 (fun j hj => (away j hj).symm)⟩
  · change RelatedPatch (step instructions[2]! s) (step instructions[2]! t) a b
    rw [instructionEffect2 s run, instructionEffect2 t trun]
    have away : ∀ j < 8, s.regs.rsp + 40 + BitVec.ofNat 64 j ≠ a := by
      have h := safe true (s.regs.rsp + 0#64 + 40#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rsp + 40) s.regs.rsi 8 (fun j hj => (away j hj).symm)⟩
  · change RelatedPatch (step instructions[3]! s) (step instructions[3]! t) a b
    rw [instructionEffect3 s run, instructionEffect3 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[4]! s) (step instructions[4]! t) a b
    rw [instructionEffect4 s run, instructionEffect4 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩

  · apply (mplexLocal peer_call) rel run (-27596)
    intro j hj
    exact (safe true (s.regs.rsp - 8#64) 8 List.mem_cons_self j hj).symm
  · change RelatedPatch (step instructions[6]! s) (step instructions[6]! t) a b
    rw [instructionEffect6 s run, instructionEffect6 t trun]
    have away : ∀ j < 8, s.regs.rsp + 48 + BitVec.ofNat 64 j ≠ a := by
      have h := safe false (s.regs.rsp + 0#64 + 48#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsp + 48) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[7]! s) (step instructions[7]! t) a b
    rw [instructionEffect7 s run, instructionEffect7 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[8]! s) (step instructions[8]! t) a b
    rw [instructionEffect8 s run, instructionEffect8 t trun]
    exact afterBranch rel run .e 42
  · change RelatedPatch (step instructions[9]! s) (step instructions[9]! t) a b
    rw [instructionEffect9 s run, instructionEffect9 t trun]
    have away : ∀ j < 8, s.regs.rsp + 32 + BitVec.ofNat 64 j ≠ a := by
      have h := safe false (s.regs.rsp + 0#64 + 32#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsp + 32) away
    refine ⟨?_, rel.2⟩
    simp only [effect, eq]
    rfl
  · change RelatedPatch (step instructions[10]! s) (step instructions[10]! t) a b
    rw [instructionEffect10 s run, instructionEffect10 t trun]
    have away : ∀ j < 8, s.regs.rsp + 40 + BitVec.ofNat 64 j ≠ a := by
      have h := safe false (s.regs.rsp + 0#64 + 40#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsp + 40) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[11]! s) (step instructions[11]! t) a b
    rw [instructionEffect11 s run, instructionEffect11 t trun]
    have away : ∀ j < 8, s.regs.rax + 144 + BitVec.ofNat 64 j ≠ a := by
      have h := safe false (s.regs.rax + 0#64 + 144#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rax + 144) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[12]! s) (step instructions[12]! t) a b
    rw [instructionEffect12 s run, instructionEffect12 t trun]
    have away : ∀ j < 8, s.regs.rsi + 24 + BitVec.ofNat 64 j ≠ a := by
      have h := safe false (s.regs.rsi + 0#64 + 24#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    have eq := same (s.regs.rsi + 24) away
    refine ⟨?_, rel.2⟩
    simp only [effect, load, eq]
    rfl
  · change RelatedPatch (step instructions[13]! s) (step instructions[13]! t) a b
    rw [instructionEffect13 s run, instructionEffect13 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[14]! s) (step instructions[14]! t) a b
    rw [instructionEffect14 s run, instructionEffect14 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[15]! s) (step instructions[15]! t) a b
    rw [instructionEffect15 s run, instructionEffect15 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[16]! s) (step instructions[16]! t) a b
    rw [instructionEffect16 s run, instructionEffect16 t trun]
    have away : ∀ j < 8, s.regs.rax + 144 + BitVec.ofNat 64 j ≠ a := by
      have h := safe true (s.regs.rax + 0#64 + 144#64) 8 List.mem_cons_self
      simpa only [BitVec.add_zero] using h
    rw [rel.1]
    exact ⟨rfl, writeN_commute rel.2 (s.regs.rax + 144) s.regs.rcx 8 (fun j hj => (away j hj).symm)⟩
  · change RelatedPatch (step instructions[17]! s) (step instructions[17]! t) a b
    rw [instructionEffect17 s run, instructionEffect17 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[18]! s) (step instructions[18]! t) a b
    rw [instructionEffect18 s run, instructionEffect18 t trun]

    rw [rel.1]
    change RelatedPatch (s.setRipChecked _) (({s with mem := t.mem} : Cpu).setRipChecked _) a b
    simp only [Cpu.setRipChecked]
    split
    · exact ⟨rfl, rel.2⟩
    · simp only [Cpu.halt, run]
      exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[19]! s) (step instructions[19]! t) a b
    rw [instructionEffect19 s run, instructionEffect19 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · change RelatedPatch (step instructions[20]! s) (step instructions[20]! t) a b
    rw [instructionEffect20 s run, instructionEffect20 t trun]
    rw [rel.1]
    exact ⟨rfl, rel.2⟩
  · exact (mplexLocal peer_return) rel run (safe false s.regs.rsp 8 List.mem_cons_self)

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

private theorem observation_mem (s : Cpu) (m : Mem) (inst : Instr) :
    Conn.X86_64.observation {s with mem := m} inst = Conn.X86_64.observation s inst := by
  cases inst with
  | mk op width =>
    cases op <;> rfl

theorem Step.patch {base : Val} {s after patched : Cpu} {event : Event}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : PeerSafe event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | caller i running pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have observed : Conn.X86_64.observation patched instructions[i.val]! =
        Conn.X86_64.observation s instructions[i.val]! := by rw [related.1, observation_mem]
    refine ⟨step instructions[i.val]! patched, ?_, instruction_patch related running i data⟩
    rw [← observed]
    exact .caller i running' pc' fetched'
  | callee edge =>
    obtain ⟨next, ran, h⟩ := edge.patch related code.2 data
    exact ⟨next, .callee ran, h⟩

end Libp2p.OnSent.X86_64
