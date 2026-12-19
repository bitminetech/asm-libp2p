import Proofs.PeerDownRISCV64Choose
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem retain (e : Boundary c p s) (l52 : Live c p s t 52)
    (sp : t.regs.get? .x2 = some c.frame)
    (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer) (delay : t.regs.get? .x6 = some c.a.q.retention)
    (old : Original c.a (loadWord p t)) (on : retained c.a.q) :
    ∃ u, Segment c.base c.caller t (retainEvents c) u ∧ Live c p s u 71 ∧
      u.mem = (storeWord p (storeWord p t (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q)).mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame := by
  have gen : loadWord p (storeWord p t (c.a.peer+152) (expiry c.a.q)) c.a.peer = (1#32 ++ c.a.q.generation) := by
    rw [loadStore (t:=t) (x:=c.a.peer+152) (y:=c.a.peer) e
      (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))) ⟨rfl,(.inr (.inl (.inl (.inl (.inl rfl)))))⟩,writeView,if_neg (by bv_omega)]
    exact old.generation
  let m52 := t
  have p52_11 : m52.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ok52 : c.readable (c.a.request+8) 8 := ⟨rfl,(.inr (.inr (.inl (.inr (.inl rfl)))))⟩
  have value52 : loadWord p m52 (c.a.request+8) = c.a.q.departure.now := by
    exact old.now
  let m53 := advanceRegister c.base 52 m52 .x5 (c.a.q.departure.now)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.a.request) (a:=c.a.request+8) (word:=c.a.q.departure.now) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok52 (e.aligned _ ok52) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p52_11)) value52 put5 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.a.request+8,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p52_11]; rfl
  have p53_5 : m53.regs.get? .x5 = some (c.a.q.departure.now) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have p53_6 : m53.regs.get? .x6 = some (c.a.q.retention) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ex53 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 53 m53) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .ADD (c.a.q.departure.now) (c.a.q.retention)
    (reg5 _ _ ((prepare_read (by decide)).trans p53_5)) (reg6 _ _ ((prepare_read (by decide)).trans p53_6)) (put5 _ _)
  let m54 := advanceRegister c.base 53 m53 .x5 (expiry c.a.q)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x5 (expiry c.a.q) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_12 : m54.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have p54_5 : m54.regs.get? .x5 = some (expiry c.a.q) := by
    simp (disch := decide) only [m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ok54 : c.writable (c.a.peer+152) := (.inr (.inl (.inr (.inr (.inr (.inr rfl))))))
  let m55 := storeAdvanced p c.base 54 m54 (c.a.peer+152) (expiry c.a.q)
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (ptr:=c.a.peer) (a:=c.a.peer+152) (word:=expiry c.a.q) e
    (.Regidx 5) (.Regidx 12) 152 rfl ok54 (alignWrite e ok54) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p54_12)) (reg5 _ _ ((prepare_read (by decide)).trans p54_5)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.a.peer+152,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x12).map fun a => (a+152#64,8)) = _
    rw [p54_12]; rfl
  have p55_12 : m55.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ok55 : c.readable (c.a.peer) 8 := ⟨rfl,(.inr (.inl (.inl (.inl (.inl rfl)))))⟩
  have value55 : loadWord p m55 (c.a.peer) = (1#32 ++ c.a.q.generation) := by
    exact gen
  let m56 := advanceRegister c.base 55 m55 .x5 ((1#32 ++ c.a.q.generation))
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.a.peer) (a:=c.a.peer) (word:=(1#32 ++ c.a.q.generation)) e
    (.Regidx 12) (.Regidx 5) 0 .x5 id rfl ok55 (e.aligned _ ok55) (by change c.a.peer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p55_12)) value55 put5 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.a.peer,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p55_12]; simp
  have p56_5 : m56.regs.get? .x5 = some ((1#32 ++ c.a.q.generation)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ex56 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 56 m56) _ (.Regidx 5) (.Regidx 5) .ADDI ((1#32 ++ c.a.q.generation)) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p56_5)) (put5 _ _)
  let m57 := advanceRegister c.base 56 m56 .x5 ((1#32 ++ c.a.q.generation) + 1#64)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x5 ((1#32 ++ c.a.q.generation) + 1#64) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have p57_5 : m57.regs.get? .x5 = some ((1#32 ++ c.a.q.generation) + 1#64) := by
    exact advance_known _ _ _ _ _ (by decide)
  have ex57 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 57 m57) _ (.Regidx 5) (.Regidx 5) .SLLI ((1#32 ++ c.a.q.generation) + 1#64) 32
    (reg5 _ _ ((prepare_read (by decide)).trans p57_5)) (put5 _ _)
  let m58 := advanceRegister c.base 57 m57 .x5 (((1#32 ++ c.a.q.generation) + 1#64) <<< 32)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x5 (((1#32 ++ c.a.q.generation) + 1#64) <<< 32) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have p58_5 : m58.regs.get? .x5 = some (((1#32 ++ c.a.q.generation) + 1#64) <<< 32) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ex58 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 58 m58) _ (.Regidx 5) (.Regidx 5) .SRLI (((1#32 ++ c.a.q.generation) + 1#64) <<< 32) 32
    (reg5 _ _ ((prepare_read (by decide)).trans p58_5)) (put5 _ _)
  let m59 := advanceRegister c.base 58 m58 .x5 ((((1#32 ++ c.a.q.generation) + 1#64) <<< 32) >>> 32)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x5 ((((1#32 ++ c.a.q.generation) + 1#64) <<< 32) >>> 32) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have ex59 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 59 m59) _ (.Regidx 0) (.Regidx 6) .ADDI (0#64) 2
    rfl (put6 _ _)
  let m60 := advanceRegister c.base 59 m59 .x6 (2#64)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x6 (2#64) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have p60_6 : m60.regs.get? .x6 = some (2#64) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ex60 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 60 m60) _ (.Regidx 6) (.Regidx 6) .SLLI (2#64) 32
    (reg6 _ _ ((prepare_read (by decide)).trans p60_6)) (put6 _ _)
  let m61 := advanceRegister c.base 60 m60 .x6 (8589934592#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x6 (8589934592#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_5 : m61.regs.get? .x5 = some ((((1#32 ++ c.a.q.generation) + 1#64) <<< 32) >>> 32) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have p61_6 : m61.regs.get? .x6 = some (8589934592#64) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ex61 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 61 m61) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .ADD ((((1#32 ++ c.a.q.generation) + 1#64) <<< 32) >>> 32) (8589934592#64)
    (reg5 _ _ ((prepare_read (by decide)).trans p61_5)) (reg6 _ _ ((prepare_read (by decide)).trans p61_6)) (put5 _ _)
  have complete : BehaviourPenalty.RISCV64.registerResult .ADD
      ((((1#32 ++ c.a.q.generation)+1#64) <<< 32) >>> 32) 8589934592#64 =
        nextSlot c.a.q := nextShift c.a.q on
  rw [complete] at ex61
  let m62 := advanceRegister c.base 61 m61 .x5 (nextSlot c.a.q)
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x5 (nextSlot c.a.q) rfl (by decide) rfl ex61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  have p62_12 : m62.regs.get? .x12 = some (c.a.peer) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have p62_5 : m62.regs.get? .x5 = some (nextSlot c.a.q) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp,req,peer,delay]
  have ok62 : c.writable (c.a.peer) := (.inr (.inl (.inl rfl)))
  let m63 := storeAdvanced p c.base 62 m62 (c.a.peer) (nextSlot c.a.q)
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (ptr:=c.a.peer) (a:=c.a.peer) (word:=nextSlot c.a.q) e
    (.Regidx 5) (.Regidx 12) 0 rfl ok62 (alignWrite e ok62) (by change c.a.peer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p62_12)) (reg5 _ _ ((prepare_read (by decide)).trans p62_5)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.a.peer,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p62_12]; simp
  obtain ⟨jump,done⟩ := stepJump (j:=71) e l63 32 rfl rfl
  let m64 := redirect c.base 63 71 m63
  have r63 : Recorded c (event c.base 63) m63 m64 := jump.recorded rfl
  refine ⟨m64,(r52 (r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (.done _))))))))))))),done,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,sp]

theorem retainFrame (e : Boundary c p s)
    (mem : u.mem = (storeWord p (storeWord p t (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q)).mem) :
    Delta p c.a.cleaned t u := by
  have d0 := Delta.refl p c.a.cleaned t
  have d1 := Delta.word e d0 (a:=c.a.peer+152) (.inr (.inl (.inr (.inr (.inr (.inr rfl))))))
    (fun i hi => Args.cleanWord (.inr (.inr (.inr (.inr rfl)))) ⟨i,hi,rfl⟩) (expiry c.a.q)
  have d2 := Delta.word e d1 (a:=c.a.peer) (.inr (.inl (.inl rfl)))
    (fun i hi => Args.cleanWord (.inl rfl) ⟨i,hi,rfl⟩) (nextSlot c.a.q)
  exact d2.same mem

end Libp2p.PeerDown.RISCV64
