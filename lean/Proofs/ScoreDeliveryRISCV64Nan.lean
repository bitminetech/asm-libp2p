import Proofs.ScoreDeliveryRISCV64CSR
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem nanStore (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 64 (storeWord p m a x) f mask) (addr : t.regs.get? .x10 = some a) :
    ∃ u, Segment c.base c.caller t [event c.base 64,event c.base 65,event c.base 66,event c.base 67 (some (a,8))] u ∧
      StateAt c p s u 68 (storeWord p m a 0x7ff8000000000000) f mask := by
  obtain ⟨l64,sp,mem,ctl,slots⟩ := h
  let m64 := t
  let m65 := advanceRegister c.base 64 t .x13 4096#64
  have ex64 := ShellSize.RISCV64.execute_lui (prepared c.base 64 t) (.Regidx 13) 1 _ (put13 _ _)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x13 4096#64 rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) t m65 := h64.recorded rfl
  have src65 : m65.regs.get? .x13 = some (4096#64) := by
    simp (disch := decide) only [m65,m64,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,addr]
  let m66 := advanceRegister c.base 65 m65 .x13 (4095#64)
  have ex65 := Observed.RISCV64.execute_addi (prepared c.base 65 m65)
    _ (.Regidx 13) (.Regidx 13) (-1#12) (4096#64)
    (reg13 _ _ ((prepare_read (by decide)).trans src65)) (put13 _ _)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x13 (4095#64) rfl (by decide) rfl ex65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have src66 : m66.regs.get? .x13 = some (4095#64) := by
    simp (disch := decide) only [m66,m65,m64,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,addr]
  let m67 := advanceRegister c.base 66 m66 .x13 (0x7ff8000000000000#64)
  have ex66 := execute_slli (prepared c.base 66 m66)
    _ (.Regidx 13) (.Regidx 13) 51 _ (by decide)
    (reg13 _ _ ((prepare_read (by decide)).trans src66)) (put13 _ _)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x13 (0x7ff8000000000000#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have ptr67 : m67.regs.get? .x10 = some (a) := by
    simp (disch := decide) only [m67,m66,m65,m64,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,addr]
  have val67 : m67.regs.get? .x13 = some (0x7ff8000000000000#64) := by
    simp (disch := decide) only [m67,m66,m65,m64,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,addr]
  have ok67 : c.writable (a) := (.inr aok)
  let m68 := storeAdvanced p c.base 67 m67 (a) (0x7ff8000000000000#64)
  obtain ⟨h67,l68⟩ := l67.store (j:=68) (word:=0x7ff8000000000000#64) (ptr:=a) (a:=a) e
    (.Regidx 13) (.Regidx 10) 0 rfl ok67 (alignWrite e ok67) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr67)) (reg13 _ _ ((prepare_read (by decide)).trans val67)) rfl
  have r67 : Recorded c (event c.base 67 (some (a,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [ptr67]; simp
  have eq : m68.mem = (storeWord p t a 0x7ff8000000000000).mem := rfl
  refine ⟨m68,r64 (r65 (r66 (r67 (.done _)))),l68,?_,(Frame.overwrite mem _).same eq,?_,
    (Slots.store e slots (.inr (.inr aok)) _).same eq⟩
  all_goals simp (disch := decide) only [controls,m68,m67,m66,m65,m64,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,addr] <;> exact ctl

theorem nanCap (e : Boundary c p s) (aok : c.counter a) (n : nan cap = true)
    (h : StateAt c p s t 60 (storeWord p m a x) f mask) (addr : t.regs.get? .x10 = some a)
    (bound : t.regs.get? .x13 = some cap) :
    ∃ u, Segment c.base c.caller t (nanPath c a cap) u ∧
      StateAt c p s u 68 (storeWord p m a 0x7ff8000000000000) (if signaling cap then raised f 16 else f) mask := by
  obtain ⟨l60,sp,mem,ctl,slots⟩ := h
  let m60 := t
  have src60 : m60.regs.get? .x13 = some (cap) := by
    exact bound
  let m61 := advanceRegister c.base 60 m60 .x15 ((cap) <<< (12 : Nat))
  have ex60 := execute_slli (prepared c.base 60 m60)
    _ (.Regidx 13) (.Regidx 15) 12 _ (by decide)
    (reg13 _ _ ((prepare_read (by decide)).trans src60)) (put15 _ _)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x15 ((cap) <<< (12 : Nat)) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl

  let v := go c.base 61 64 m61 (signaling cap = false)
  have cond := test61 e l61 (advance_known _ _ _ _ _ (by decide)) n
  obtain ⟨h61,live⟩ := l61.choose (j:=64) (k:=62) e rfl (signaling cap = false) cond
  have r61 : Recorded c (event c.base 61) m61 v := h61.recorded rfl
  have start : Segment c.base c.caller t [event c.base 60,event c.base 61] v := r60 (r61 (.done _))
  have eq : v.mem = t.mem := go_mem _ _ _ _ _
  have arg : v.regs.get? .x10 = some a := by
    simp (disch := decide) only [v,go_other,m61,m60,advance_other,addr]
  have ready : StateAt c p s v (if signaling cap = false then 64 else 62) (storeWord p m a x) f mask := by
    refine ⟨live,?_,mem.same eq,?_,slots.same eq⟩
    all_goals simp (disch := decide) only [v,go_other,controls,m61,m60,advance_other,sp] <;> exact ctl
  unfold nanPath
  cases sig : signaling cap
  · rw [if_pos sig] at ready
    obtain ⟨u,g,done⟩ := nanStore e aok ready arg
    exact ⟨u,by simp only [Bool.false_eq_true,if_false,List.append_nil]; exact start.append g,done⟩
  rw [if_neg (by rw [sig]; decide : ¬signaling cap = false)] at ready
  obtain ⟨w,d,st,reg⟩ := invalid e ready arg
  obtain ⟨u,g,done⟩ := nanStore e aok st reg
  exact ⟨u,(start.append d).append g,done⟩

end Libp2p.ScoreDelivery.RISCV64
