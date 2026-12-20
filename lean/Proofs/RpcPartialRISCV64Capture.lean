import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem advanceField (e : Boundary c p s) (wire : Word)
    (h : At c p s t (c.base+200))
    (val48 : (view p t).read64 (c.frame+56) = x)
    (val49 : (view p t).read64 (c.frame+64) = y)
    (val50 : (view p t).read64 (c.frame+184) = v)
    (val55 : (view p t).read64 (c.frame+160) = wire) :
    ∃ u, Segment c.base c.caller t (advanceFieldEvents c) u ∧ At c p s u (c.base+232) ∧
      (view p u) = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some (wire) := by
  let m50 := t
  have l50 : Live c p s m50 50 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p50_2 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok50 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value50 : loadWord p m50 (c.frame+56) = x := by
    rw [readView]
    simp only [m50,kept_view,store_view e]
    exact val48
  let m51 := advanceRegister c.base 50 m50 .x14 (x)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok50 (e.readAligned _ _ ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50_2)) value50 put14 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+56,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p50_2]; rfl
  have p51_2 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok51 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value51 : loadWord p m51 (c.frame+64) = y := by
    rw [readView]
    simp only [m51,m50,kept_view,store_view e]
    exact val49
  let m52 := advanceRegister c.base 51 m51 .x15 (y)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok51 (e.readAligned _ _ ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p51_2)) value51 put15 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+64,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p51_2]; rfl
  have p52_2 : m52.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok52 : c.access (c.frame+184) 8 := ⟨rfl,(.inl ⟨184,by decide,by decide,by decide,rfl⟩)⟩
  have value52 : loadWord p m52 (c.frame+184) = v := by
    rw [readView]
    simp only [m52,m51,m50,kept_view,store_view e]
    exact val50
  let m53 := advanceRegister c.base 52 m52 .x16 (v)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.frame) (a:=c.frame+184) (word:=v) e
    (.Regidx 2) (.Regidx 16) 184 .x16 id rfl ok52 (e.readAligned _ _ ok52) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p52_2)) value52 put16 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.frame+184,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p52_2]; rfl
  have p53_15 : m53.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p53_16 : m53.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex53 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 53 m53) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .SUB (y) (v)
    (reg15 _ _ ((prepare_read (by decide)).trans p53_15)) (reg16 _ _ ((prepare_read (by decide)).trans p53_16)) (put15 _ _)
  let m54 := advanceRegister c.base 53 m53 .x15 ((y - v))
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x15 ((y - v)) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_2 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p54_15 : m54.regs.get? .x15 = some ((y - v)) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok54 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m55 := storeAdvanced p c.base 54 m54 (c.frame+64) ((y - v))
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (ptr:=c.frame) (a:=c.frame+64) (word:=(y - v)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok54 (e.writeAligned _ ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p54_2)) (reg15 _ _ ((prepare_read (by decide)).trans p54_15)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+64,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p54_2]; rfl
  have p55_16 : m55.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p55_14 : m55.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex55 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 55 m55) _ (.Regidx 16) (.Regidx 14) (.Regidx 16) .ADD (v) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p55_16)) (reg14 _ _ ((prepare_read (by decide)).trans p55_14)) (put16 _ _)
  let m56 := advanceRegister c.base 55 m55 .x16 ((v + x))
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x16 ((v + x)) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p56_16 : m56.regs.get? .x16 = some ((v + x)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok56 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m57 := storeAdvanced p c.base 56 m56 (c.frame+56) ((v + x))
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (ptr:=c.frame) (a:=c.frame+56) (word:=(v + x)) e
    (.Regidx 16) (.Regidx 2) 56 rfl ok56 (e.writeAligned _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) (reg16 _ _ ((prepare_read (by decide)).trans p56_16)) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+56,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p56_2]; rfl
  have p57_2 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok57 : c.access (c.frame+160) 8 := ⟨rfl,(.inl ⟨160,by decide,by decide,by decide,rfl⟩)⟩
  have value57 : loadWord p m57 (c.frame+160) = wire := by
    rw [readView]
    simp only [m57,m56,m55,m54,m53,m52,m51,m50,kept_view,store_view e]
    rw [savedWord e _ (c.frame+56) (c.frame+160) _ ⟨56,by decide,by decide,by decide,rfl⟩ ⟨160,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+64) (c.frame+160) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨160,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val55
  let m58 := advanceRegister c.base 57 m57 .x15 (wire)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+160) (word:=wire) e
    (.Regidx 2) (.Regidx 15) 160 .x15 id rfl ok57 (e.readAligned _ _ ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p57_2)) value57 put15 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+160,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p57_2]; rfl
  have fr51 : Same c p s m51 := Same.advance h.frame c.base 50 .x14 (x)
  have fr52 : Same c p s m52 := Same.advance fr51 c.base 51 .x15 (y)
  have fr53 : Same c p s m53 := Same.advance fr52 c.base 52 .x16 (v)
  have fr54 : Same c p s m54 := Same.advance fr53 c.base 53 .x15 ((y - v))
  have fr55 : Same c p s m55 := store_frame e fr54 ok54
  have fr56 : Same c p s m56 := Same.advance fr55 c.base 55 .x16 ((v + x))
  have fr57 : Same c p s m57 := store_frame e fr56 ok56
  have fr58 : Same c p s m58 := Same.advance fr57 c.base 57 .x15 (wire)
  have mem : view p m58 = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    simp only [m58,m57,m56,m55,m54,m53,m52,m51,m50,kept_view,store_view e]
  have saved : Slots c s (view p m58) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨m58,(r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (.done _))))))))),⟨⟨l58.stable,fr58,saved⟩,l58.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem bytesField (e : Boundary c p s) (size : Word)
    (h : At c p s t (c.base+240))
    (in4 : t.regs.get? .x14 = some (x))
    (val57 : (view p t).read64 (c.frame+152) = y)
    (val58 : (view p t).read64 (c.frame+168) = v)
    (val60 : (view p t).read64 (c.frame+176) = size) :
    ∃ u, Segment c.base c.caller t (bytesFieldEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + v)) ∧
      u.regs.get? .x15 = some (y) ∧
      u.regs.get? .x17 = some (size) := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p60_2 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok60 : c.access (c.frame+152) 8 := ⟨rfl,(.inl ⟨152,by decide,by decide,by decide,rfl⟩)⟩
  have value60 : loadWord p m60 (c.frame+152) = y := by
    rw [readView]
    simp only [m60,kept_view,store_view e]
    exact val57
  let m61 := advanceRegister c.base 60 m60 .x15 (y)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=c.frame) (a:=c.frame+152) (word:=y) e
    (.Regidx 2) (.Regidx 15) 152 .x15 id rfl ok60 (e.readAligned _ _ ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p60_2)) value60 put15 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+152,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p60_2]; rfl
  have p61_2 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok61 : c.access (c.frame+168) 8 := ⟨rfl,(.inl ⟨168,by decide,by decide,by decide,rfl⟩)⟩
  have value61 : loadWord p m61 (c.frame+168) = v := by
    rw [readView]
    simp only [m61,m60,kept_view,store_view e]
    exact val58
  let m62 := advanceRegister c.base 61 m61 .x16 (v)
  obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=c.frame) (a:=c.frame+168) (word:=v) e
    (.Regidx 2) (.Regidx 16) 168 .x16 id rfl ok61 (e.readAligned _ _ ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p61_2)) value61 put16 rfl (by decide) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+168,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p61_2]; rfl
  have p62_14 : m62.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p62_16 : m62.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex62 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 62 m62) _ (.Regidx 14) (.Regidx 16) (.Regidx 14) .ADD (x) (v)
    (reg14 _ _ ((prepare_read (by decide)).trans p62_14)) (reg16 _ _ ((prepare_read (by decide)).trans p62_16)) (put14 _ _)
  let m63 := advanceRegister c.base 62 m62 .x14 ((x + v))
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x14 ((x + v)) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have p63_2 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok63 : c.access (c.frame+176) 8 := ⟨rfl,(.inl ⟨176,by decide,by decide,by decide,rfl⟩)⟩
  have value63 : loadWord p m63 (c.frame+176) = size := by
    rw [readView]
    simp only [m63,m62,m61,m60,kept_view,store_view e]
    exact val60
  let m64 := advanceRegister c.base 63 m63 .x17 (size)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.frame) (a:=c.frame+176) (word:=size) e
    (.Regidx 2) (.Regidx 17) 176 .x17 id rfl ok63 (e.readAligned _ _ ok63) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p63_2)) value63 put17 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.frame+176,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p63_2]; rfl
  have fr61 : Same c p s m61 := Same.advance h.frame c.base 60 .x15 (y)
  have fr62 : Same c p s m62 := Same.advance fr61 c.base 61 .x16 (v)
  have fr63 : Same c p s m63 := Same.advance fr62 c.base 62 .x14 ((x + v))
  have fr64 : Same c p s m64 := Same.advance fr63 c.base 63 .x17 (size)
  have mem : view p m64 = (view p t) := by
    simp only [m64,m63,m62,m61,m60,kept_view,store_view e]
  have saved : Slots c s (view p m64) := by
    simp only [mem]
    exact h.saved
  refine ⟨m64,(r60 (r61 (r62 (r63 (.done _))))),⟨⟨l64.stable,fr64,saved⟩,l64.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem captureMetadata (e : Boundary c p s)
    (h : At c p s t (c.base+288))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (captureMetadataEvents c) u ∧ At c p s u (c.base+296) ∧
      (view p u) = (((view p t).write64 (c.frame+104) (x)).write64 (c.frame+112) (y)) := by
  let m72 := t
  have l72 : Live c p s m72 72 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p72_2 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p72_14 : m72.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok72 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m73 := storeAdvanced p c.base 72 m72 (c.frame+104) (x)
  obtain ⟨h72,l73⟩ := l72.store (j:=73) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 14) (.Regidx 2) 104 rfl ok72 (e.writeAligned _ ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p72_2)) (reg14 _ _ ((prepare_read (by decide)).trans p72_14)) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+104,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p72_2]; rfl
  have p73_2 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p73_17 : m73.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok73 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m74 := storeAdvanced p c.base 73 m73 (c.frame+112) (y)
  obtain ⟨h73,l74⟩ := l73.store (j:=74) (ptr:=c.frame) (a:=c.frame+112) (word:=y) e
    (.Regidx 17) (.Regidx 2) 112 rfl ok73 (e.writeAligned _ ok73) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p73_2)) (reg17 _ _ ((prepare_read (by decide)).trans p73_17)) rfl
  have r73 : Recorded c (event c.base 73 (some (c.frame+112,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p73_2]; rfl
  have fr73 : Same c p s m73 := store_frame e h.frame ok72
  have fr74 : Same c p s m74 := store_frame e fr73 ok73
  have mem : view p m74 = (((view p t).write64 (c.frame+104) (x)).write64 (c.frame+112) (y)) := by
    simp only [m74,m73,m72,kept_view,store_view e]
  have saved : Slots c s (view p m74) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) (x)) 112 (by decide) (by decide) (by decide) (y))
  refine ⟨m74,(r72 (r73 (.done _))),⟨⟨l74.stable,fr74,saved⟩,l74.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m74,m73,m72,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem captureTopic (e : Boundary c p s)
    (h : At c p s t (c.base+300))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (captureTopicEvents c) u ∧ At c p s u (c.base+308) ∧
      (view p u) = (((view p t).write64 (c.frame+120) (x)).write64 (c.frame+128) (y)) := by
  let m75 := t
  have l75 : Live c p s m75 75 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p75_2 : m75.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p75_14 : m75.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok75 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m76 := storeAdvanced p c.base 75 m75 (c.frame+120) (x)
  obtain ⟨h75,l76⟩ := l75.store (j:=76) (ptr:=c.frame) (a:=c.frame+120) (word:=x) e
    (.Regidx 14) (.Regidx 2) 120 rfl ok75 (e.writeAligned _ ok75) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p75_2)) (reg14 _ _ ((prepare_read (by decide)).trans p75_14)) rfl
  have r75 : Recorded c (event c.base 75 (some (c.frame+120,8))) m75 m76 := by
    apply h75.recorded
    change event c.base 75 ((m75.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p75_2]; rfl
  have p76_2 : m76.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p76_17 : m76.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok76 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m77 := storeAdvanced p c.base 76 m76 (c.frame+128) (y)
  obtain ⟨h76,l77⟩ := l76.store (j:=77) (ptr:=c.frame) (a:=c.frame+128) (word:=y) e
    (.Regidx 17) (.Regidx 2) 128 rfl ok76 (e.writeAligned _ ok76) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p76_2)) (reg17 _ _ ((prepare_read (by decide)).trans p76_17)) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame+128,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p76_2]; rfl
  have fr76 : Same c p s m76 := store_frame e h.frame ok75
  have fr77 : Same c p s m77 := store_frame e fr76 ok76
  have mem : view p m77 = (((view p t).write64 (c.frame+120) (x)).write64 (c.frame+128) (y)) := by
    simp only [m77,m76,m75,kept_view,store_view e]
  have saved : Slots c s (view p m77) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (x)) 128 (by decide) (by decide) (by decide) (y))
  refine ⟨m77,(r75 (r76 (.done _))),⟨⟨l77.stable,fr77,saved⟩,l77.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem captureGroup (e : Boundary c p s)
    (h : At c p s t (c.base+312))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (captureGroupEvents c) u ∧ At c p s u (c.base+320) ∧
      (view p u) = (((view p t).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
  let m78 := t
  have l78 : Live c p s m78 78 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p78_14 : m78.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok78 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m79 := storeAdvanced p c.base 78 m78 (c.frame+72) (x)
  obtain ⟨h78,l79⟩ := l78.store (j:=79) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 14) (.Regidx 2) 72 rfl ok78 (e.writeAligned _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) (reg14 _ _ ((prepare_read (by decide)).trans p78_14)) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+72,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p78_2]; rfl
  have p79_2 : m79.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p79_17 : m79.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok79 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m80 := storeAdvanced p c.base 79 m79 (c.frame+80) (y)
  obtain ⟨h79,l80⟩ := l79.store (j:=80) (ptr:=c.frame) (a:=c.frame+80) (word:=y) e
    (.Regidx 17) (.Regidx 2) 80 rfl ok79 (e.writeAligned _ ok79) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p79_2)) (reg17 _ _ ((prepare_read (by decide)).trans p79_17)) rfl
  have r79 : Recorded c (event c.base 79 (some (c.frame+80,8))) m79 m80 := by
    apply h79.recorded
    change event c.base 79 ((m79.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p79_2]; rfl
  have fr79 : Same c p s m79 := store_frame e h.frame ok78
  have fr80 : Same c p s m80 := store_frame e fr79 ok79
  have mem : view p m80 = (((view p t).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    simp only [m80,m79,m78,kept_view,store_view e]
  have saved : Slots c s (view p m80) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨m80,(r78 (r79 (.done _))),⟨⟨l80.stable,fr80,saved⟩,l80.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem captureMessage (e : Boundary c p s)
    (h : At c p s t (c.base+324))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (captureMessageEvents c) u ∧ At c p s u (c.base+332) ∧
      (view p u) = (((view p t).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
  let m81 := t
  have l81 : Live c p s m81 81 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p81_2 : m81.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p81_14 : m81.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok81 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m82 := storeAdvanced p c.base 81 m81 (c.frame+88) (x)
  obtain ⟨h81,l82⟩ := l81.store (j:=82) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 14) (.Regidx 2) 88 rfl ok81 (e.writeAligned _ ok81) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p81_2)) (reg14 _ _ ((prepare_read (by decide)).trans p81_14)) rfl
  have r81 : Recorded c (event c.base 81 (some (c.frame+88,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p81_2]; rfl
  have p82_2 : m82.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p82_17 : m82.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok82 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m83 := storeAdvanced p c.base 82 m82 (c.frame+96) (y)
  obtain ⟨h82,l83⟩ := l82.store (j:=83) (ptr:=c.frame) (a:=c.frame+96) (word:=y) e
    (.Regidx 17) (.Regidx 2) 96 rfl ok82 (e.writeAligned _ ok82) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p82_2)) (reg17 _ _ ((prepare_read (by decide)).trans p82_17)) rfl
  have r82 : Recorded c (event c.base 82 (some (c.frame+96,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p82_2]; rfl
  have fr82 : Same c p s m82 := store_frame e h.frame ok81
  have fr83 : Same c p s m83 := store_frame e fr82 ok82
  have mem : view p m83 = (((view p t).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
    simp only [m83,m82,m81,kept_view,store_view e]
  have saved : Slots c s (view p m83) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (x)) 96 (by decide) (by decide) (by decide) (y))
  refine ⟨m83,(r81 (r82 (.done _))),⟨⟨l83.stable,fr83,saved⟩,l83.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m83,m82,m81,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


end Libp2p.RpcPartial.RISCV64
