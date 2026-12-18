import Proofs.OnPartialSendRISCV64Ready
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem chooseFull (e : Boundary c p s) (l48 : Live c p s t 48)
    (mem : t.mem = (ready c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (fullPath c) u ∧ Live c p s u 55 ∧
      u.mem = (ready c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x11 = some (c.request+448) := by
  let m48 := t
  have ptr48 : m48.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok48 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (ok24 c)⟩
  have read48 : loadWord p m48 (c.frame+24) = c.request := by
    rw [sameRead p mem]; exact keep24 e (rest (readyTail e))
  let m49 := advanceRegister c.base 48 m48 .x11 (c.request)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok48 (alignRead e ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr48))
    read48 put11 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+24,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr48]; rfl
  have src49 : m49.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 11) (.Regidx 11) 448 _
    (reg11 _ _ ((prepare_read (by decide)).trans src49)) (put11 _ _)
  let m50 := advanceRegister c.base 49 m49 .x11 (c.request+448)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x11 (c.request+448) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  let m51 := redirect c.base 50 55 m50
  obtain ⟨h50,l51⟩ := jump50 e l50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  refine ⟨m51,r48 (r49 (r50 (.done _))),l51,mem,?_,?_⟩
  · simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl

theorem chooseMetadata (e : Boundary c p s) (l51 : Live c p s t 51)
    (mem : t.mem = (ready c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (metadataPath c) u ∧ Live c p s u (if metaLen c.q = 0#64 then 60 else 54) ∧
      u.mem = (ready c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x11 = some (c.request) := by
  let m51 := t
  have ptr51 : m51.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok51 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (ok24 c)⟩
  have read51 : loadWord p m51 (c.frame+24) = c.request := by
    rw [sameRead p mem]; exact keep24 e (rest (readyTail e))
  let m52 := advanceRegister c.base 51 m51 .x11 (c.request)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok51 (alignRead e ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put11 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+24,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr51]; rfl
  have ptr52 : m52.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok52 : c.readable (c.request+288) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read52 : loadWord p m52 (c.request+288) = metaLen c.q := by
    exact (requestAt e ((ownedChange e (rest (readyTail e))).same mem) 288 (by decide)).trans e.inputs.metadata
  let m53 := advanceRegister c.base 52 m52 .x13 (metaLen c.q)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.request) (a:=c.request+288) (word:=metaLen c.q) e
    (.Regidx 11) (.Regidx 13) 288 .x13 id rfl ok52 (alignRead e ok52) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr52))
    read52 put13 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.request+288,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x11).map (fun y => (y + (288#64),8))) = _
    rw [ptr52]; rfl
  have bl : m53.regs.get? .x13 = some (metaLen c.q) := by
    simp (disch := decide) only [m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  let m54 := go c.base 53 60 m53 (metaLen c.q = 0#64)
  obtain ⟨h53,l54⟩ := l53.choose (j:=60) (k:=54) e rfl (metaLen c.q = 0#64) (branch53 e l53 bl)
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  refine ⟨m54,r51 (r52 (r53 (.done _))),l54,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  · simp (disch := decide) only [m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl

theorem chooseShort (e : Boundary c p s) (l54 : Live c p s t 54)
    (mem : t.mem = (ready c p s).mem) (sp : t.regs.get? .x2 = some c.frame) (a : t.regs.get? .x11 = some c.request) :
    ∃ u, Segment c.base c.caller t (shortPath c) u ∧ Live c p s u 55 ∧
      u.mem = (ready c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x11 = some (c.request+296) := by
  let m54 := t
  have src54 : m54.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,a,BitVec.add_zero] <;> rfl
  have ex54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _ (.Regidx 11) (.Regidx 11) 296 _
    (reg11 _ _ ((prepare_read (by decide)).trans src54)) (put11 _ _)
  let m55 := advanceRegister c.base 54 m54 .x11 (c.request+296)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x11 (c.request+296) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  refine ⟨m55,r54 (.done _),l55,mem,?_,?_⟩
  · simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,a,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,a,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
