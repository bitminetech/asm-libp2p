import Proofs.IdxDelRISCV64Move
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem side0 (e : Boundary c p s) {h j o : Nat} {num : Word} (_hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : ¬ h < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 59 (word h) (some (word j)) ∧ u.regs.get? .x5 = some num ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : ¬ (word j).toNat < (word h).toNat := by simp [word]; omega
  have test54 : (word o).toNat ≤ (word h).toNat := by simp [word]; omega
  have order : h ≤ j := by omega
  have comp : o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_neg test53] at ex53
  let t1 := proceed c.base 53 t0
  obtain ⟨h53,l1⟩ := l0.fall (j:=54) e rfl ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex54 := branch54 e l1 r16at1 r6at1
  dsimp only at ex54
  erw [if_pos test54] at ex54
  let t2 := redirect c.base 54 59 t1
  obtain ⟨h54,l2⟩ := l1.taken (j:=59) e ex54
  have edge54 : Recorded c (event c.base 54) t1 t2 := h54.recorded rfl
  have r10at2 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at2 : t2.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at2 : t2.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at2 : t2.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at2 : t2.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at2 : t2.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at2 : t2.regs.get? .x5 = some (num) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact numEq
  exact ⟨t2,edge53 (edge54 (.done _)),⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,r5at2,rfl⟩

theorem side1 (e : Boundary c p s) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : j < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 59 (word h) (some (word j)) ∧ u.regs.get? .x5 = some num ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : ¬ (word j).toNat < (word h).toNat := by simp [word]; omega
  have test54 : ¬ (word o).toNat ≤ (word h).toNat := by simp [word]; omega
  have test55 : (word j).toNat < (word o).toNat := by simp [word]; omega
  have order : h ≤ j := by omega
  have comp : ¬ o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,c2,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_neg test53] at ex53
  let t1 := proceed c.base 53 t0
  obtain ⟨h53,l1⟩ := l0.fall (j:=54) e rfl ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex54 := branch54 e l1 r16at1 r6at1
  dsimp only at ex54
  erw [if_neg test54] at ex54
  let t2 := proceed c.base 54 t1
  obtain ⟨h54,l2⟩ := l1.fall (j:=55) e rfl ex54
  have edge54 : Recorded c (event c.base 54) t1 t2 := h54.recorded rfl
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r6at2 : t2.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r6at1
  have ex55 := branch55 e l2 r17at2 r6at2
  dsimp only at ex55
  erw [if_pos test55] at ex55
  let t3 := redirect c.base 55 59 t2
  obtain ⟨h55,l3⟩ := l2.taken (j:=59) e ex55
  have edge55 : Recorded c (event c.base 55) t2 t3 := h55.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at3 : t3.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at3 : t3.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at3 : t3.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at3 : t3.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at3 : t3.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact r17at2
  have r5at3 : t3.regs.get? .x5 = some (num) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact numEq
  exact ⟨t3,edge53 (edge54 (edge55 (.done _))),⟨l3,r10at3,r12at3,r13at3,r14at3,r15at3,r16at3,r17at3⟩,r5at3,rfl⟩

theorem side2 (e : Boundary c p s) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : ¬ j < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 49 (word h) (some (word j)) ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : ¬ (word j).toNat < (word h).toNat := by simp [word]; omega
  have test54 : ¬ (word o).toNat ≤ (word h).toNat := by simp [word]; omega
  have test55 : ¬ (word j).toNat < (word o).toNat := by simp [word]; omega
  have order : h ≤ j := by omega
  have comp : ¬ o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,c2,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_neg test53] at ex53
  let t1 := proceed c.base 53 t0
  obtain ⟨h53,l1⟩ := l0.fall (j:=54) e rfl ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex54 := branch54 e l1 r16at1 r6at1
  dsimp only at ex54
  erw [if_neg test54] at ex54
  let t2 := proceed c.base 54 t1
  obtain ⟨h54,l2⟩ := l1.fall (j:=55) e rfl ex54
  have edge54 : Recorded c (event c.base 54) t1 t2 := h54.recorded rfl
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r6at2 : t2.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r6at1
  have ex55 := branch55 e l2 r17at2 r6at2
  dsimp only at ex55
  erw [if_neg test55] at ex55
  let t3 := proceed c.base 55 t2
  obtain ⟨h55,l3⟩ := l2.fall (j:=56) e rfl ex55
  have edge55 : Recorded c (event c.base 55) t2 t3 := h55.recorded rfl
  let t4 := redirect c.base 56 49 t3
  obtain ⟨h56,l4⟩ := l3.taken (j:=49) e (jump56 e l3)
  have edge56 : Recorded c (event c.base 56) t3 t4 := h56.recorded rfl
  have r10at4 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at4 : t4.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at4 : t4.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at4 : t4.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at4 : t4.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at4 : t4.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at4 : t4.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact r17at2
  exact ⟨t4,edge53 (edge54 (edge55 (edge56 (.done _)))),⟨l4,r10at4,r12at4,r13at4,r14at4,r15at4,r16at4,r17at4⟩,rfl⟩

theorem side3 (e : Boundary c p s) {h j o : Nat} {num : Word} (_hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : h < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 49 (word h) (some (word j)) ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : (word j).toNat < (word h).toNat := by simp [word]; omega
  have test57 : (word h).toNat < (word o).toNat := by simp [word]; omega
  have order : ¬ h ≤ j := by omega
  have comp : ¬ o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_pos test53] at ex53
  let t1 := redirect c.base 53 57 t0
  obtain ⟨h53,l1⟩ := l0.taken (j:=57) e ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex57 := branch57 e l1 r16at1 r6at1
  dsimp only at ex57
  erw [if_pos test57] at ex57
  let t2 := redirect c.base 57 49 t1
  obtain ⟨h57,l2⟩ := l1.taken (j:=49) e ex57
  have edge57 : Recorded c (event c.base 57) t1 t2 := h57.recorded rfl
  have r10at2 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at2 : t2.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at2 : t2.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at2 : t2.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at2 : t2.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at2 : t2.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t2,edge53 (edge57 (.done _)),⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,rfl⟩

theorem side4 (e : Boundary c p s) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : ¬ j < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 49 (word h) (some (word j)) ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : (word j).toNat < (word h).toNat := by simp [word]; omega
  have test57 : ¬ (word h).toNat < (word o).toNat := by simp [word]; omega
  have test58 : (word o).toNat ≤ (word j).toNat := by simp [word]; omega
  have order : ¬ h ≤ j := by omega
  have comp : o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,c2,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_pos test53] at ex53
  let t1 := redirect c.base 53 57 t0
  obtain ⟨h53,l1⟩ := l0.taken (j:=57) e ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex57 := branch57 e l1 r16at1 r6at1
  dsimp only at ex57
  erw [if_neg test57] at ex57
  let t2 := proceed c.base 57 t1
  obtain ⟨h57,l2⟩ := l1.fall (j:=58) e rfl ex57
  have edge57 : Recorded c (event c.base 57) t1 t2 := h57.recorded rfl
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r6at2 : t2.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r6at1
  have ex58 := branch58 e l2 r17at2 r6at2
  dsimp only at ex58
  erw [if_pos test58] at ex58
  let t3 := redirect c.base 58 49 t2
  obtain ⟨h58,l3⟩ := l2.taken (j:=49) e ex58
  have edge58 : Recorded c (event c.base 58) t2 t3 := h58.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at3 : t3.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at3 : t3.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at3 : t3.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at3 : t3.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at3 : t3.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact r17at2
  exact ⟨t3,edge53 (edge57 (edge58 (.done _))),⟨l3,r10at3,r12at3,r13at3,r14at3,r15at3,r16at3,r17at3⟩,rfl⟩

theorem side5 (e : Boundary c p s) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : j < o)
    (inv : Frame c p s t 53 (word h) (some (word j)) ∧
      t.regs.get? .x6 = some (word o) ∧ t.regs.get? .x5 = some num) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base h j o) u ∧
      Frame c p s u 59 (word h) (some (word j)) ∧ u.regs.get? .x5 = some num ∧ u.mem = t.mem := by
  obtain ⟨fr,origin,numEq⟩ := inv
  have test53 : (word j).toNat < (word h).toNat := by simp [word]; omega
  have test57 : ¬ (word h).toNat < (word o).toNat := by simp [word]; omega
  have test58 : ¬ (word o).toNat ≤ (word j).toNat := by simp [word]; omega
  have order : ¬ h ≤ j := by omega
  have comp : o ≤ h := by omega
  simp only [decideTrace,order,comp,c1,c2,if_true,if_false,List.append_nil]
  let t0 := t
  have l0 := fr.live
  have ex53 := branch53 e l0 fr.cur fr.hole
  dsimp only at ex53
  erw [if_pos test53] at ex53
  let t1 := redirect c.base 53 57 t0
  obtain ⟨h53,l1⟩ := l0.taken (j:=57) e ex53
  have edge53 : Recorded c (event c.base 53) t0 t1 := h53.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r6at1 : t1.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact origin
  have ex57 := branch57 e l1 r16at1 r6at1
  dsimp only at ex57
  erw [if_neg test57] at ex57
  let t2 := proceed c.base 57 t1
  obtain ⟨h57,l2⟩ := l1.fall (j:=58) e rfl ex57
  have edge57 : Recorded c (event c.base 57) t1 t2 := h57.recorded rfl
  have r17at2 : t2.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r6at2 : t2.regs.get? .x6 = some (word o) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r6at1
  have ex58 := branch58 e l2 r17at2 r6at2
  dsimp only at ex58
  erw [if_neg test58] at ex58
  let t3 := proceed c.base 58 t2
  obtain ⟨h58,l3⟩ := l2.fall (j:=59) e rfl ex58
  have edge58 : Recorded c (event c.base 58) t2 t3 := h58.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at3 : t3.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at3 : t3.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at3 : t3.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at3 : t3.regs.get? .x16 = some (word h) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at3 : t3.regs.get? .x17 = some (word j) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact r17at2
  have r5at3 : t3.regs.get? .x5 = some (num) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact numEq
  exact ⟨t3,edge53 (edge57 (edge58 (.done _))),⟨l3,r10at3,r12at3,r13at3,r14at3,r15at3,r16at3,r17at3⟩,r5at3,rfl⟩

end Libp2p.IdxDel.RISCV64
