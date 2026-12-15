import Proofs.IdxDelRISCV64Hash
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




theorem foundHome (e : Boundary c p s) {x : Entry} {acc : Word} {origin : Nat} {j : Option Word}
    (inv : Reducing c p s t (word c.q.slots) j x acc origin 0) :
    ∃ u, Segment c.base c.caller t (foundHomeTrace c.base) u ∧
      Frame c p s u 41 (word c.q.slots) (some (word origin)) ∧ u.mem = t.mem := by
  obtain ⟨fr,num,res,count,accum⟩ := inv
  rw [if_pos rfl] at fr
  have test39 : ¬ word c.q.slots ≠ word c.q.slots := fun h => h rfl
  let t0 := t
  have l0 := fr.live
  have ex39 := branch39 e l0 fr.hole fr.slots
  dsimp only at ex39
  erw [if_neg test39] at ex39
  let t1 := proceed c.base 39 t0
  obtain ⟨h39,l1⟩ := l0.fall (j:=40) e rfl ex39
  have edge39 : Recorded c (event c.base 39) t0 t1 := h39.recorded rfl
  let m40 := prepared c.base 40 t1
  have r6at1 : t1.regs.get? .x6 = some (word origin) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact res
  have ex40 := Observed.RISCV64.execute_addi m40 _ (.Regidx 6) (.Regidx 17) (0) _ (reg6 m40 _ ((prepare_read (by decide)).trans r6at1)) (put17 m40 _)
  erw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at ex40
  let t2 := advanceRegister c.base 40 t1 .x17 (word origin)
  obtain ⟨h40,l2⟩ := l1.writeReg (j:=41) e .x17 (word origin) rfl (by decide) rfl ex40
  have edge40 : Recorded c (event c.base 40) t1 t2 := h40.recorded rfl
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
  have r16at2 : t2.regs.get? .x16 = some ((word c.q.slots)) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at2 : t2.regs.get? .x17 = some (word origin) := by
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t2,edge39 (edge40 (.done _)),⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,rfl⟩

theorem checkHole (e : Boundary c p s) {x : Entry} {acc : Word} {origin : Nat} {h j : Word} (test39 : h ≠ word c.q.slots)
    (inv : Reducing c p s t h (some j) x acc origin 0) :
    ∃ u, Segment c.base c.caller t (checkTrace c.base) u ∧
      Frame c p s u 53 h (some j) ∧ u.regs.get? .x6 = some (word origin) ∧ u.regs.get? .x5 = some (word x.index) ∧ u.mem = t.mem := by
  obtain ⟨fr,num,res,count,accum⟩ := inv
  rw [if_pos rfl] at fr
  let t0 := t
  have l0 := fr.live
  have ex39 := branch39 e l0 fr.hole fr.slots
  dsimp only at ex39
  erw [if_pos test39] at ex39
  let t1 := redirect c.base 39 53 t0
  obtain ⟨h39,l1⟩ := l0.taken (j:=53) e ex39
  have edge39 : Recorded c (event c.base 39) t0 t1 := h39.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r6at1 : t1.regs.get? .x6 = some (word origin) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact res
  have r5at1 : t1.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact num
  exact ⟨t1,edge39 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,r6at1,r5at1,rfl⟩

theorem occupied (e : Boundary c p s) {h : Word} {i : Nat} (hi : i < c.q.slots) {x : Entry}
    (hx : x ∈ c.q.target :: c.q.entries)
    (data43 : loadCell p t (cell c.state i) = value x)
    (inv : Frame c p s t 41 h (some (word i))) :
    ∃ u, Segment c.base c.caller t (probeTrace c.base (cell c.state i)) u ∧
      Frame c p s u 45 h (some (word i)) ∧ u.regs.get? .x5 = some (word (x.index+1)) ∧ u.mem = t.mem := by
  have fr := inv
  have ok43 := readSlot e hi
  let raw : Cell := value x

  have ext : raw.setWidth 64 = word (x.index+1) := value_extend e.valid hx
  have test44 : ¬ raw.setWidth 64 = 0 := by
    rw [ext]
    have hi' := (e.valid.bounds x hx).1
    have lim := e.valid.upper
    exact fun h => Nat.succ_ne_zero x.index ((word_eq (i:=x.index+1) (j:=0) (by omega) (by decide)).mp h)
  let t0 := t
  have l0 := fr.live
  let m41 := prepared c.base 41 t0
  have ex41 := IdxAdd.RISCV64.execute_slli m41 _ (.Regidx 17) (.Regidx 7) _ (reg17 m41 _ ((prepare_read (by decide)).trans fr.cur)) (put7 m41 _)
  erw [cell_scale] at ex41
  let t1 := advanceRegister c.base 41 t0 .x7 (word (i*4))
  obtain ⟨h41,l1⟩ := l0.writeReg (j:=42) e .x7 (word (i*4)) rfl (by decide) rfl ex41
  have edge41 : Recorded c (event c.base 41) t0 t1 := h41.recorded rfl
  let m42 := prepared c.base 42 t1
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r7at1 : t1.regs.get? .x7 = some (word (i*4)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex42 := Observed.RISCV64.execute_add m42 _ (.Regidx 7) (.Regidx 10) (.Regidx 7) _ _ (reg10 m42 _ ((prepare_read (by decide)).trans r10at1)) (reg7 m42 _ ((prepare_read (by decide)).trans r7at1)) (put7 m42 _)
  let t2 := advanceRegister c.base 42 t1 .x7 (cell c.state i)
  obtain ⟨h42,l2⟩ := l1.writeReg (j:=43) e .x7 (cell c.state i) rfl (by decide) rfl ex42
  have edge42 : Recorded c (event c.base 42) t1 t2 := h42.recorded rfl
  have r7at2 : t2.regs.get? .x7 = some (cell c.state i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have pair43 := Live.readCell e l2 ok43 r7at2
  dsimp only at pair43
  have val43 : loadCell p t2 (cell c.state i) = raw := data43
  rw [val43] at pair43
  let t3 := advanceRegister c.base 43 t2 .x5 (raw.setWidth 64)
  obtain ⟨h43,l3⟩ := pair43
  have edge43 : Recorded c (event c.base 43 (some (cell c.state i,4))) t2 t3 := by
    apply h43.recorded
    change event c.base 43 ((t2.regs.get? .x7).map (fun x => (x + (0#64),4))) = _
    rw [r7at2]; simp only [Option.map_some,BitVec.add_zero]
  have r5at3 : t3.regs.get? .x5 = some (raw.setWidth 64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex44 := branch44 e l3 r5at3
  dsimp only at ex44
  erw [if_neg test44] at ex44
  let t4 := proceed c.base 44 t3
  obtain ⟨h44,l4⟩ := l3.fall (j:=45) e rfl ex44
  have edge44 : Recorded c (event c.base 44) t3 t4 := h44.recorded rfl
  have r10at4 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r10at1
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
  have r16at4 : t4.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at4 : t4.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at4 : t4.regs.get? .x5 = some (raw.setWidth 64) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact r5at3
  rw [ext] at r5at4
  exact ⟨t4,edge41 (edge42 (edge43 (edge44 (.done _)))),⟨l4,r10at4,r12at4,r13at4,r14at4,r15at4,r16at4,r17at4⟩,r5at4,rfl⟩

theorem empty (e : Boundary c p s) {h : Word} {i : Nat} (hi : i < c.q.slots)
    (data43 : loadCell p t (cell c.state i) = 0)
    (inv : Frame c p s t 41 h (some (word i))) :
    ∃ u, Segment c.base c.caller t (probeTrace c.base (cell c.state i)) u ∧
      Frame c p s u 65 h (some (word i)) ∧ u.mem = t.mem := by
  have fr := inv
  have ok43 := readSlot e hi
  let raw : Cell := 0
  have test44 : raw.setWidth 64 = 0 := rfl
  let t0 := t
  have l0 := fr.live
  let m41 := prepared c.base 41 t0
  have ex41 := IdxAdd.RISCV64.execute_slli m41 _ (.Regidx 17) (.Regidx 7) _ (reg17 m41 _ ((prepare_read (by decide)).trans fr.cur)) (put7 m41 _)
  erw [cell_scale] at ex41
  let t1 := advanceRegister c.base 41 t0 .x7 (word (i*4))
  obtain ⟨h41,l1⟩ := l0.writeReg (j:=42) e .x7 (word (i*4)) rfl (by decide) rfl ex41
  have edge41 : Recorded c (event c.base 41) t0 t1 := h41.recorded rfl
  let m42 := prepared c.base 42 t1
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r7at1 : t1.regs.get? .x7 = some (word (i*4)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex42 := Observed.RISCV64.execute_add m42 _ (.Regidx 7) (.Regidx 10) (.Regidx 7) _ _ (reg10 m42 _ ((prepare_read (by decide)).trans r10at1)) (reg7 m42 _ ((prepare_read (by decide)).trans r7at1)) (put7 m42 _)
  let t2 := advanceRegister c.base 42 t1 .x7 (cell c.state i)
  obtain ⟨h42,l2⟩ := l1.writeReg (j:=43) e .x7 (cell c.state i) rfl (by decide) rfl ex42
  have edge42 : Recorded c (event c.base 42) t1 t2 := h42.recorded rfl
  have r7at2 : t2.regs.get? .x7 = some (cell c.state i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have pair43 := Live.readCell e l2 ok43 r7at2
  dsimp only at pair43
  have val43 : loadCell p t2 (cell c.state i) = raw := data43
  rw [val43] at pair43
  let t3 := advanceRegister c.base 43 t2 .x5 (raw.setWidth 64)
  obtain ⟨h43,l3⟩ := pair43
  have edge43 : Recorded c (event c.base 43 (some (cell c.state i,4))) t2 t3 := by
    apply h43.recorded
    change event c.base 43 ((t2.regs.get? .x7).map (fun x => (x + (0#64),4))) = _
    rw [r7at2]; simp only [Option.map_some,BitVec.add_zero]
  have r5at3 : t3.regs.get? .x5 = some (raw.setWidth 64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex44 := branch44 e l3 r5at3
  dsimp only at ex44
  erw [if_pos test44] at ex44
  let t4 := redirect c.base 44 65 t3
  obtain ⟨h44,l4⟩ := l3.taken (j:=65) e ex44
  have edge44 : Recorded c (event c.base 44) t3 t4 := h44.recorded rfl
  have r10at4 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r10at1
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
  have r16at4 : t4.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at4 : t4.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t4,edge41 (edge42 (edge43 (edge44 (.done _)))),⟨l4,r10at4,r12at4,r13at4,r14at4,r15at4,r16at4,r17at4⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
