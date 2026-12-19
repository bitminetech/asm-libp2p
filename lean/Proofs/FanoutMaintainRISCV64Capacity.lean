import Proofs.FanoutMaintainRISCV64Rewind
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Capacity (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (if (retained c.a.q).length < goal c.a.q then c.base+236 else c.base+400) (goal c.a.q) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  stop : t.regs.get? .x15 = some (word ((retained c.a.q).length))
  amount : t.regs.get? .x5 = some (word (goal c.a.q))
  data : Before c.a (view p t)

theorem capacity (e : Boundary c p s) (h : FullAt c p s t) :
    ∃ u, Segment c.base c.caller t (capacityEvents c) u ∧ Capacity c p s u := by
  have fits : goal c.a.q < 2^64 := by
    have := e.geometry.degree
    unfold goal
    split <;> omega
  have cnt : (retained c.a.q).length < 2^64 := by
    have := retained_bound c.a.q
    have := e.geometry.count
    omega
  let m57 := t
  have l57 : Live c p s m57 57 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p57_2 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok57 : c.access (c.frame+56) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩)
  have value57 : loadWord p m57 (c.frame+56) = word (goal c.a.q) := by
    rw [readView];exact h.saved.degree
  let m58 := advanceRegister c.base 57 m57 .x5 (word (goal c.a.q))
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+56) (word:=word (goal c.a.q)) e
    (.Regidx 2) (.Regidx 5) 56 .x5 id rfl ok57 (e.readAligned _ _ ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p57_2)) value57 put5 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+56,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p57_2]; rfl
  have rhs : m58.regs.get? .x5 = some (word (goal c.a.q)) := by
    simp (disch := decide) only [m58,advance_known]
  have lhs : m58.regs.get? .x15 = some (word (retained c.a.q).length) := by
    simp (disch := decide) only [m58,m57,advance_other,h.stop]
  have run := (stepBranch (j:=100) (k:=59) e l58 168 (.Regidx 15) (.Regidx 5)
    .BGEU (word (retained c.a.q).length) (word (goal c.a.q)) rfl rfl rfl
    (reg15 _ _ ((prepare_read (by decide)).trans lhs)) (reg5 _ _ ((prepare_read (by decide)).trans rhs))).1
  rw [carry,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt cnt,Nat.mod_eq_of_lt fits] at run
  by_cases need : (retained c.a.q).length < goal c.a.q
  · rw [if_neg (by simp [Nat.not_le.mpr need])] at run
    obtain ⟨edge,live⟩ := l58.fall (j:=59) e rfl run
    refine ⟨_,r57 (edge.recorded (data:=none) rfl (.done _)),
      ⟨⟨⟨live.stable,h.frame,h.saved⟩,?_,?_⟩,?_,?_,?_,?_,?_,?_,h.data⟩⟩
    · rw [if_pos need]
      exact live.pc
    all_goals simp (disch := decide) only [m58,m57,advance_known,advance_other,
      redirected,proceeded,h.stack,h.peers,h.column,h.transfer,h.list,h.stop,id]
  · rw [if_pos (by simp [Nat.le_of_not_lt need])] at run
    obtain ⟨edge,live⟩ := l58.taken (j:=100) e run
    refine ⟨_,r57 (edge.recorded (data:=none) rfl (.done _)),
      ⟨⟨⟨live.stable,h.frame,h.saved⟩,?_,?_⟩,?_,?_,?_,?_,?_,?_,h.data⟩⟩
    · rw [if_neg need]
      exact live.pc
    all_goals simp (disch := decide) only [m58,m57,advance_known,advance_other,
      redirected,proceeded,h.stack,h.peers,h.column,h.transfer,h.list,h.stop,id]

end Libp2p.FanoutMaintain.RISCV64
