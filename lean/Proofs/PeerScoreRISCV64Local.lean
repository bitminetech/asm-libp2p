import Proofs.PeerScoreRISCV64Slots
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



theorem Live.slotLoad {a b : Fin 166} (l : Live c p s t a) (e : Boundary c p s) (f : File)
    (sp : t.regs.get? .x2 = some c.frame)
    (dst : regidx) (reg : Register) (castWord : Word → RegisterType reg)
    (imm : BitVec 12) (i : Nat) (bound : i < 176) (align : i % 8 = 0)
    (shape : (siteAt a).scalar = .LOAD (imm,.Regidx 2,dst,false,8))
    (effective : sign_extend (m := 64) imm = word i)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (vol : volatile reg = true) (next : .nextPC ≠ reg) (pc : reg ≠ .PC)
    (seq : sequentialTarget 0 a = sitePC 0 b) :
    ∃ u, Segment c.base c.caller t f [event c.base a (some (c.frame + word i,8))] u f ∧
      Live c p s u b ∧ Changed t u reg ∧ u.regs.get? reg = some (castWord (slotValue c p t i)) := by
  refine l.wordLoad e f (.Regidx 2) dst imm reg castWord (slotOperand e i bound align rfl)
    shape (congrArg (c.frame + ·) effective)
    (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans sp)) write vol next pc ?_ seq
  unfold observe
  rw [shape]
  change (⟨_,_,(t.regs.get? .x2).map fun v => (v + sign_extend (m := 64) imm,8)⟩ : Observation) = _
  rw [sp,effective]
  rfl

theorem Live.jal {i : Fin 166} (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (imm : BitVec 21) (target link : Word)
    (shape : (siteAt i).scalar = .JAL (imm,.Regidx 1))
    (dest : sitePC c.base i + imm.signExtend 64 = target)
    (seq : sequentialTarget c.base i = link)
    (even : target.toNat % 2 = 0)
    (obs : observe c.base (siteAt i) t = event c.base i) :
    ∃ u, Segment c.base c.caller t f [event c.base i] u f ∧ Stable p s u ∧
      Changed t u .x1 ∧ u.regs.get? .PC = some target ∧ u.regs.get? .x1 = some link := by
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base i t).regs.get? .PC = some (sitePC c.base i) :=
    (prepare_read (by decide)).trans l.pc
  have aligned : Sail.BitVec.access (sitePC c.base i + imm.signExtend 64) 0 = 0#1 := by
    rw [dest]
    have eq := VarintLength.RISCV64.aligned_offset _ even 0 (by decide)
    simpa using eq
  have ex := MplexHeader.RISCV64.execute_call (prepared c.base i t) _ (sequentialTarget c.base i)
    imm current (read_put _ _ _) aligned (e.profile _ prep).1
  rw [dest,seq] at ex
  let m := put (put (prepared c.base i t) .nextPC target) .x1 link
  have edge : Edge c i t (put m .PC target) := by
    apply l.step e
    · intro g
      rw [shape]
      exact integer_run g _ ex
    · unfold m
      rw [getOther _ _ _ _ (by decide),read_put]
  refine ⟨_,?_,((prep.put .nextPC target rfl).put .x1 link rfl).put .PC target rfl,
    ⟨rfl,?_⟩,read_put _ _ _,?_⟩
  · rw [← obs]; exact edge f (.done _ _)
  · intro r hr ne
    rw [getOther _ _ _ _ hr.1,getOther _ _ _ _ ne,getOther _ _ _ _ hr.2.1,prepare_read hr.2.1]
  · rw [getOther _ _ _ _ (by decide),read_put]

theorem jump27 (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 27) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 27] u f ∧ Stable p s u ∧
      Changed t u .x1 ∧ u.regs.get? .PC = some c.peerIndex ∧ u.regs.get? .x1 = some (c.base+112) := by
  refine l.jal e f (2076276#21) _ _ rfl ?_ ?_ lib.index.even rfl
  · change c.base + 108#64 + (2076276#21).signExtend 64 = c.base - 20768
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change c.base + 108#64 + 4#64 = _
    rw [BitVec.add_assoc];rfl

theorem jump38 (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 38) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 38] u f ∧ Stable p s u ∧
      Changed t u .x1 ∧ u.regs.get? .PC = some c.params ∧ u.regs.get? .x1 = some (c.base+156) := by
  refine l.jal e f (2096536#21) _ _ rfl ?_ ?_ lib.parameters.even rfl
  · change c.base + 152#64 + (2096536#21).signExtend 64 = c.base - 464
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change c.base + 152#64 + 4#64 = _
    rw [BitVec.add_assoc];rfl

theorem jump51 (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 51) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 51] u f ∧ Stable p s u ∧
      Changed t u .x1 ∧ u.regs.get? .PC = some c.cell ∧ u.regs.get? .x1 = some (c.base+208) := by
  refine l.jal e f (2076308#21) _ _ rfl ?_ ?_ lib.pair.even rfl
  · change c.base + 204#64 + (2076308#21).signExtend 64 = c.base - 20640
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change c.base + 204#64 + 4#64 = _
    rw [BitVec.add_assoc];rfl

theorem jump129 (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 129) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 129] u f ∧ Stable p s u ∧
      Changed t u .x1 ∧ u.regs.get? .PC = some c.count ∧ u.regs.get? .x1 = some (c.base+520) := by
  refine l.jal e f (156#21) _ _ rfl ?_ ?_ lib.ip.even rfl
  · change c.base + 516#64 + (156#21).signExtend 64 = c.base + 672
    rw [BitVec.add_assoc];rfl
  · change c.base + 516#64 + 4#64 = _
    rw [BitVec.add_assoc];rfl

end Libp2p.PeerScore.RISCV64
