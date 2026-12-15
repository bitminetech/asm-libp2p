import Proofs.PeerIdX86_64Steps
import Models.PeerIdX86_64Contract
import Proofs.VarintPutX86_64Concurrency

namespace Libp2p.PeerId.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq may_readN writeN_commute readEq_patch write_commute)

private theorem readsSame {s : Cpu} {m : Mem} {w : Peer}
    (same : ReadEq m (s.mem.write w.1 w.2)) (inst : Nat)
    (safe : Spares w (observationAt s inst)) (size : Size) (addr : Val)
    (observed : (observationAt s inst).read = some (addr, size.bytes)) :
    m.readSize size addr = s.mem.readSize size addr := by
  apply may_readN
  intro i h
  rw [same, Mem.read_write_ne _ _ _ _ (safe.1 _ _ observed i h)]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem effectPeer (back : Val) (s : Cpu) (m : Mem) (w : Peer)
    (same : ReadEq m (s.mem.write w.1 w.2)) (i : Nat) (bound : i < 23)
    (safe : Spares w (observationAt s i)) :
    RelatedPatch (stepEffectWith back s i) (stepEffectWith back {s with mem := m} i) w.1 w.2 := by
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    have field : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi :=
      readsSame same _ safe .q _ rfl
  all_goals try
    have field : m.readSize .q (s.regs.rdi + 8) = s.mem.readSize .q (s.regs.rdi + 8) :=
      readsSame same _ safe .q _ rfl
  all_goals try
    have field : m.read (s.regs.rsi + s.regs.rax) = s.mem.read (s.regs.rsi + s.regs.rax) := by
      have apart : s.regs.rsi + s.regs.rax ≠ w.1 := by
        simpa using safe.1 (s.regs.rsi + s.regs.rax) 1 rfl 0 (by decide)
      rw [same, Mem.read_write_ne _ _ _ _ apart]
  all_goals try
    have field : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      readsSame same _ safe .q _ rfl
  all_goals try
    have writable : ReadEq (m.writeSize .q s.regs.rdx s.regs.r8)
        ((s.mem.writeSize .q s.regs.rdx s.regs.r8).write w.1 w.2) :=
      writeN_commute same _ _ _ (safe.2 _ _ rfl)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 8) 0)
        ((s.mem.write (s.regs.rdx + 8) 0).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 8) := by simpa using safe.2 (s.regs.rdx + 8) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 9) (s.regs.r8.truncate 8))
        ((s.mem.write (s.regs.rdx + 9) (s.regs.r8.truncate 8)).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 9) := by simpa using safe.2 (s.regs.rdx + 9) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 10) 8)
        ((s.mem.write (s.regs.rdx + 10) 8).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 10) := by simpa using safe.2 (s.regs.rdx + 10) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 11) (s.regs.r8.truncate 8))
        ((s.mem.write (s.regs.rdx + 11) (s.regs.r8.truncate 8)).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 11) := by simpa using safe.2 (s.regs.rdx + 11) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 12) 18)
        ((s.mem.write (s.regs.rdx + 12) 18).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 12) := by simpa using safe.2 (s.regs.rdx + 12) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.rdx + 13) (s.regs.rcx.truncate 8))
        ((s.mem.write (s.regs.rdx + 13) (s.regs.rcx.truncate 8)).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.rdx + 13) := by simpa using safe.2 (s.regs.rdx + 13) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals try
    have writable : ReadEq (m.write (s.regs.r9 + s.regs.rax) (s.regs.r8.truncate 8))
        ((s.mem.write (s.regs.r9 + s.regs.rax) (s.regs.r8.truncate 8)).write w.1 w.2) := by
      have apart : w.1 ≠ (s.regs.r9 + s.regs.rax) := by simpa using safe.2 (s.regs.r9 + s.regs.rax) 1 rfl 0 (by decide)
      exact fun x => (readEq_patch same _ _ x).trans (write_commute _ _ _ _ _ apart x)
  all_goals
    simp [RelatedPatch, stepEffectWith, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt, *]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem stepPeer {s t : Cpu} {w : Peer} (i : Fin 23)
    (patch : RelatedPatch s t w.1 w.2) (live : s.ms = none) (safe : Spares w (observationAt s i.val)) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) w.1 w.2 := by
  have tLive : t.ms = none := (congrArg Cpu.ms patch.1).trans live
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound, instruction_effect i s live, instruction_effect i t tLive]
  have lifted := effectPeer backDelta s t.mem w patch.2 i.val i.isLt safe
  rw [← patch.1] at lifted
  exact lifted

theorem fetchPeer {base : Val} {s t : Cpu} {w : Peer}
    (patch : RelatedPatch s t w.1 w.2) (outside : SparesImage base w) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip patch.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [patch.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

theorem permits_same {rights : Rights} {s t : Cpu} (regs : t.regs = s.regs) (i : Nat) :
    permits rights t i = permits rights s i := by
  unfold permits
  split <;> simp only [regs]

theorem observe_same {s t : Cpu} (regs : t.regs = s.regs) (pc : t.rip = s.rip) (i : Nat) :
    observationAt t i = observationAt s i := by
  simp only [observationAt, regs, pc]

theorem FirstReturn.patch {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) {w : Peer} (code : SparesImage base w)
    (data : ∀ o ∈ events, Spares w o) {s' : Cpu}
    (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', FirstReturn rights base stop s' events t' ∧ RelatedPatch t t' w.1 w.2 := by
  induction run generalizing s' with
  | done s returns => exact ⟨s', .done s' ((congrArg Cpu.rip initial.1).trans returns), initial⟩
  | @next s t rest i before live fetched read execute more ih =>
    have related := stepPeer i initial live (data _ List.mem_cons_self)
    obtain ⟨t', trailing, final⟩ := ih (fun o h => data o (List.mem_cons_of_mem _ h)) related
    have regs := congrArg Cpu.regs initial.1
    have pc := congrArg Cpu.rip initial.1
    have halted := congrArg Cpu.ms initial.1
    refine ⟨t', ?_, final⟩
    have run' := FirstReturn.next i (fun h => before (pc.symm.trans h)) (halted.trans live)
      ((fetchPeer initial code).trans fetched) (by rwa [permits_same regs]) (by rwa [pc]) trailing
    simpa only [observe_same regs pc] using run'

end Libp2p.PeerId.X86_64
