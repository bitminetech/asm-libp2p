import Proofs.KeepOutboundX86_64Steps
import Proofs.KeepOutboundX86_64Data
import Proofs.KeepOutboundX86_64Prologue

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)

def spill (c : Context) (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | n+1 => (spill c s n).writeSize .q (c.slot (13-n)) (saved s (13-n))

theorem spillCore (e : Entry c s) (hk : k ≤ 6) : Core c s c.input.peers (spill c s k) := by
  induction k with
  | zero => exact .initial e
  | succ k ih => exact (ih (by omega)).push e (k:=13-k) (by omega) _

theorem spillSaved (c : Context) (s : Cpu) : Saved c s (spill c s 6) := by
  suffices h : ∀ n ≤ 6, ∀ i, 14-n ≤ i → i < 14 →
      (spill c s n).readSize .q (c.slot i) = saved s i from h 6 (by decide)
  intro n hn
  induction n with
  | zero => intro i hi l; omega
  | succ n ih =>
    intro i hi l
    rw [spill]
    by_cases eq : i = 13 - n
    · subst i;exact readSize_writeSize_q _ _ _
    rw [unchanged _ _ (by omega) (by omega) eq]
    exact ih (by omega) i (by omega) l

def saveTrace (c : Context) := [slotOp c 0 true 13,slotOp c 1 true 12,slotOp c 2 true 11,
  slotOp c 4 true 10,slotOp c 6 true 9,slotOp c 8 true 8,plain c 10,plain c 14]

theorem saveSafe (c : Context) : Safe c (saveTrace c) := by
  intro ev he a ha
  simp only [saveTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [plain,slotOp,List.mem_singleton,List.not_mem_nil] at ha
  all_goals first | contradiction | subst a;exact .stack (by decide)

def prepared (c : Context) (s : Cpu) : Regs := {s.regs with rsp := c.slot 1,rbx := s.regs.rdi}

theorem save (e : Entry c s) :
    ∃ u, Steps c (saveTrace c) s u ∧ At (c.base+17) (prepared c s) (spill c s 6) u := by
  have p0 : s.rip = c.base + 0 := by simpa using e.pc
  have l0 := e.running
  obtain ⟨s1,r1,⟨p1,l1,g1,m1⟩,a1⟩ := runBlock (c:=c) (site0 _ _ _) p0 l0
    e.code
  rw [e.stack] at g1
  have sub1 : c.slot 14 - 8 = c.slot 13 := slot_prev c 13
  rw [e.stack] at r1 m1
  simp only [sub1] at r1 m1 g1
  change s1.mem = spill c s 1 at m1
  obtain ⟨s2,r2,⟨p2,l2,g2,m2⟩,a2⟩ := runBlock (c:=c) (site1 _ _ _) p1 l1
    (by rw [m1];exact (spillCore e (k:=1) (by decide)).outside.loaded e)
  rw [g1] at g2
  have sub2 : c.slot 13 - 8 = c.slot 12 := slot_prev c 12
  simp only [g1,m1] at r2 m2
  simp only [sub2] at r2 m2 g2
  change s2.mem = spill c s 2 at m2
  obtain ⟨s3,r3,⟨p3,l3,g3,m3⟩,a3⟩ := runBlock (c:=c) (site2 _ _ _) p2 l2
    (by rw [m2];exact (spillCore e (k:=2) (by decide)).outside.loaded e)
  rw [g2] at g3
  have sub3 : c.slot 12 - 8 = c.slot 11 := slot_prev c 11
  simp only [g2,m2] at r3 m3
  simp only [sub3] at r3 m3 g3
  change s3.mem = spill c s 3 at m3
  obtain ⟨s4,r4,⟨p4,l4,g4,m4⟩,a4⟩ := runBlock (c:=c) (site3 _ _ _) p3 l3
    (by rw [m3];exact (spillCore e (k:=3) (by decide)).outside.loaded e)
  rw [g3] at g4
  have sub4 : c.slot 11 - 8 = c.slot 10 := slot_prev c 10
  simp only [g3,m3] at r4 m4
  simp only [sub4] at r4 m4 g4
  change s4.mem = spill c s 4 at m4
  obtain ⟨s5,r5,⟨p5,l5,g5,m5⟩,a5⟩ := runBlock (c:=c) (site4 _ _ _) p4 l4
    (by rw [m4];exact (spillCore e (k:=4) (by decide)).outside.loaded e)
  rw [g4] at g5
  have sub5 : c.slot 10 - 8 = c.slot 9 := slot_prev c 9
  simp only [g4,m4] at r5 m5
  simp only [sub5] at r5 m5 g5
  change s5.mem = spill c s 5 at m5
  obtain ⟨s6,r6,⟨p6,l6,g6,m6⟩,a6⟩ := runBlock (c:=c) (site5 _ _ _) p5 l5
    (by rw [m5];exact (spillCore e (k:=5) (by decide)).outside.loaded e)
  rw [g5] at g6
  have sub6 : c.slot 9 - 8 = c.slot 8 := slot_prev c 8
  simp only [g5,m5] at r6 m6
  simp only [sub6] at r6 m6 g6
  change s6.mem = spill c s 6 at m6
  obtain ⟨s7,r7,⟨p7,l7,g7,m7⟩,a7⟩ := runBlock (c:=c) (site6 _ _ _) p6 l6
    (by rw [m6];exact (spillCore e (k:=6) (by decide)).outside.loaded e)
  rw [g6] at g7
  rw [m6] at m7
  have down : c.slot 8 - 56 = c.slot 1 := by unfold Context.slot;bv_omega
  simp only [down] at g7
  obtain ⟨s8,r8,⟨p8,l8,g8,m8⟩,a8⟩ := runBlock (c:=c) (site7 _ _ _) p7 l7
    (by rw [m7];exact (spillCore e (k:=6) (by decide)).outside.loaded e)
  simp only [g7] at g8
  rw [m7] at m8
  have r0 : Retires c.base [slotOp c 0 true 13] s s1 := by simpa [slotOp] using r1
  exact ⟨s8,⟨r0.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8))))))),saveSafe c,
    a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8)))))))⟩,p8,l8,g8,m8⟩

end Libp2p.KeepOutbound.X86_64
