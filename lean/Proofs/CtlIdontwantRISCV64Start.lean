import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Flow
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 120}

variable {m : Machine} {o : Response} {left head : Word}
open VarintLength.RISCV64 (patchByte)
theorem disabled (off : c.q.slots = 0) (e : Boundary c p s)
    :
    ∃ u, Segment c.base c.caller s (phase c noSlotPath) u ∧ ExitAt c p s u s := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok0 : c.readable (c.actions+16) 8 := .inl ⟨rfl,2,by decide,rfl⟩
  have mem0 : s.mem = s.mem := rfl
  let m1 := advanceRegister c.base 0 s .x16 (c.q.slots)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.slots) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) e.slotsIn put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions+16,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (c.q.slots) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex1 := branch1 e l1 v16at1
  have dec1 : (c.q.slots) = (0#64) := by exact off
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 1 118 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=118) e ex1
  refine ⟨m2,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  refine ⟨l2,?_⟩
  · exact rfl

theorem atLimit (off : c.q.slots ≠ 0) (full : ¬ c.q.count < c.q.maxMessages) (e : Boundary c p s)
    :
    ∃ u, Segment c.base c.caller s (phase c fullPath) u ∧ ExitAt c p s u s := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok0 : c.readable (c.actions+16) 8 := .inl ⟨rfl,2,by decide,rfl⟩
  have mem0 : s.mem = s.mem := rfl
  let m1 := advanceRegister c.base 0 s .x16 (c.q.slots)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.slots) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) e.slotsIn put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions+16,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (c.q.slots) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex1 := branch1 e l1 v16at1
  have dec1 : ¬((c.q.slots) = (0#64)) := by exact off
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 1 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=2) e rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok2 : c.readable (c.actions+56) 8 := .inl ⟨rfl,7,by decide,rfl⟩
  have mem2 : m2.mem = s.mem := rfl
  let m3 := advanceRegister c.base 2 m2 .x16 (c.q.count)
  obtain ⟨edge2,l3⟩ := l2.load (j:=3) (ptr:=c.actions) (a:=c.actions+56) (word:=c.q.count) e
    (.Regidx 11) (.Regidx 16) 56 .x16 (fun w => w) rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) e.countIn put16 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 2 (some (c.actions+56,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [v11at2]; rfl
  have v11at3 : m3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok3 : c.readable (c.actions+24) 8 := .inl ⟨rfl,3,by decide,rfl⟩
  have mem3 : m3.mem = s.mem := rfl
  let m4 := advanceRegister c.base 3 m3 .x17 (c.q.maxMessages)
  obtain ⟨edge3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions+24) (word:=c.q.maxMessages) e
    (.Regidx 11) (.Regidx 17) 24 .x17 (fun w => w) rfl ok3 (alignRead e ok3) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) e.maxMessagesIn put17 rfl (by decide) rfl
  have obs3 : Recorded c (event c.base 3 (some (c.actions+24,8))) m3 m4 := by
    apply edge3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [v11at3]; rfl
  have v16at4 : m4.regs.get? .x16 = some (c.q.count) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have v17at4 : m4.regs.get? .x17 = some (c.q.maxMessages) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex4 := branch4 e l4 v16at4 v17at4
  have dec4 : ¬(c.q.count) < (c.q.maxMessages) := by exact full
  dsimp only at ex4
  rw [if_pos dec4] at ex4
  let m5 := redirect c.base 4 118 m4
  obtain ⟨edge4,l5⟩ := l4.taken (j:=118) e ex4
  refine ⟨m5,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (obs2 (obs3 (edge4.recorded rfl (.done _)))))
  refine ⟨l5,?_⟩
  · exact rfl

theorem countOne (off : c.q.slots ≠ 0) (full : c.q.count < c.q.maxMessages) (e : Boundary c p s)
    :
    ∃ u, Segment c.base c.caller s (phase c countedPath) u ∧ Review c p s u (storeWord p s (c.actions+56) (c.q.count+1)) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok0 : c.readable (c.actions+16) 8 := .inl ⟨rfl,2,by decide,rfl⟩
  have mem0 : s.mem = s.mem := rfl
  let m1 := advanceRegister c.base 0 s .x16 (c.q.slots)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.slots) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) e.slotsIn put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions+16,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (c.q.slots) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex1 := branch1 e l1 v16at1
  have dec1 : ¬((c.q.slots) = (0#64)) := by exact off
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 1 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=2) e rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok2 : c.readable (c.actions+56) 8 := .inl ⟨rfl,7,by decide,rfl⟩
  have mem2 : m2.mem = s.mem := rfl
  let m3 := advanceRegister c.base 2 m2 .x16 (c.q.count)
  obtain ⟨edge2,l3⟩ := l2.load (j:=3) (ptr:=c.actions) (a:=c.actions+56) (word:=c.q.count) e
    (.Regidx 11) (.Regidx 16) 56 .x16 (fun w => w) rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) e.countIn put16 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 2 (some (c.actions+56,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [v11at2]; rfl
  have v11at3 : m3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok3 : c.readable (c.actions+24) 8 := .inl ⟨rfl,3,by decide,rfl⟩
  have mem3 : m3.mem = s.mem := rfl
  let m4 := advanceRegister c.base 3 m3 .x17 (c.q.maxMessages)
  obtain ⟨edge3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions+24) (word:=c.q.maxMessages) e
    (.Regidx 11) (.Regidx 17) 24 .x17 (fun w => w) rfl ok3 (alignRead e ok3) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) e.maxMessagesIn put17 rfl (by decide) rfl
  have obs3 : Recorded c (event c.base 3 (some (c.actions+24,8))) m3 m4 := by
    apply edge3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [v11at3]; rfl
  have v16at4 : m4.regs.get? .x16 = some (c.q.count) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have v17at4 : m4.regs.get? .x17 = some (c.q.maxMessages) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex4 := branch4 e l4 v16at4 v17at4
  have dec4 : ¬(¬(c.q.count) < (c.q.maxMessages)) := by exact fun hn => hn full
  dsimp only at ex4
  rw [if_neg dec4] at ex4
  let m5 := proceed c.base 4 m4
  obtain ⟨edge4,l5⟩ := l4.fall (j:=5) e rfl ex4
  have v16at5 : m5.regs.get? .x16 = some (c.q.count) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at5)) (put16 _ _)
  let m6 := advanceRegister c.base 5 m5 .x16 ((c.q.count) + 1#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=6) e .x16 ((c.q.count) + 1#64) rfl (by decide) rfl ex5
  have v11at6 : m6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have v16at6 : m6.regs.get? .x16 = some ((c.q.count) + 1#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr]
  have ok6 : c.writable ((c.actions)+56) := .inr (.inr (.inl rfl))
  let m7 := storeAdvanced p c.base 6 m6 ((c.actions)+56) ((c.q.count) + 1#64)
  obtain ⟨edge6,l7⟩ := l6.store (j:=7) (word:=(c.q.count) + 1#64) (ptr:=c.actions) (a:=(c.actions)+56) e
    (.Regidx 16) (.Regidx 11) 56 rfl ok6 (alignWrite e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at6)) (reg16 _ _ ((prepare_read (by decide)).trans v16at6)) rfl
  have store6 : m6.mem = s.mem := rfl
  have obs6 : Recorded c (event c.base 6 (some ((c.actions)+56,8))) m6 m7 := by
    apply edge6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [v11at6]; rfl
  refine ⟨m7,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (obs2 (obs3 (edge4.recorded rfl (edge5.recorded rfl (obs6 (.done _)))))))
  refine ⟨l7,?_, ?_,?_,?_⟩
  · exact storeEq store6 ((c.actions)+56) ((c.q.count) + 1#64) p
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,e.requestPtr,e.actionPtr,e.ringPtr,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem available (nz : left ≠ 0) (e : Boundary c p s)
    (h : Review c p s t m)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c checkPath) u ∧ ReviewAt c p s u m := by
  obtain ⟨l0,mem,old10,old11,old12⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ok0 : c.readable (c.actions+32) 8 := .inl ⟨rfl,4,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 7 t .x16 (left)
  obtain ⟨edge0,l1⟩ := l0.load (j:=8) (ptr:=c.actions) (a:=c.actions+32) (word:=left) e
    (.Regidx 11) (.Regidx 16) 32 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+32)).trans z.budget) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 7 (some (c.actions+32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 7 ((t.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (left) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ex1 := branch8 e l1 v16at1
  have dec1 : ¬((left) = (0#64)) := by exact nz
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 8 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=9) e rfl ex1
  refine ⟨m2,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  refine ⟨l2,?_, ?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem depleted (nz : left = 0) (e : Boundary c p s)
    (h : Review c p s t m)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c checkPath) u ∧ ExitAt c p s u m := by
  obtain ⟨l0,mem,old10,old11,old12⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ok0 : c.readable (c.actions+32) 8 := .inl ⟨rfl,4,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 7 t .x16 (left)
  obtain ⟨edge0,l1⟩ := l0.load (j:=8) (ptr:=c.actions) (a:=c.actions+32) (word:=left) e
    (.Regidx 11) (.Regidx 16) 32 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+32)).trans z.budget) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 7 (some (c.actions+32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 7 ((t.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (left) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ex1 := branch8 e l1 v16at1
  have dec1 : (left) = (0#64) := by exact nz
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 8 118 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=118) e ex1
  refine ⟨m2,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  refine ⟨l2,?_⟩
  · exact mem

theorem startParser (e : Boundary c p s)
    (h : ReviewAt c p s t m)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c initPath) u ∧ Inv c.ring m c p s u 0 .initial := by
  obtain ⟨l0,mem,old10,old11,old12⟩ := h
  have off : loadWord p m c.actions = word c.q.offset := by simpa [storage,word] using z.offset
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ok0 : c.readable (c.actions) 8 := .inl ⟨rfl,0,by decide,by simp [word]⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 9 t .x16 (word c.q.offset)
  obtain ⟨edge0,l1⟩ := l0.load (j:=10) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 16) 0 .x16 (fun w => w) rfl ok0 (alignRead e ok0) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions)).trans off) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 9 (some (c.actions,8))) t m1 := by
    apply edge0.recorded
    change event c.base 9 ((t.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [v11at0]; simp
  have v10at1 : m1.regs.get? .x10 = some (c.request) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have v16at1 : m1.regs.get? .x16 = some (word c.q.offset) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 10 m1) _ (.Regidx 16) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at1)) (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) (put10 _ _)
  let m2 := advanceRegister c.base 10 m1 .x10 ((c.request) + (word c.q.offset))
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=11) e .x10 ((c.request) + (word c.q.offset)) rfl (by decide) rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12]
  have ok2 : c.readable (c.actions+8) 8 := .inl ⟨rfl,1,by decide,rfl⟩
  have mem2 : m2.mem = m.mem := mem
  let m3 := advanceRegister c.base 11 m2 .x28 (word c.q.input.length)
  obtain ⟨edge2,l3⟩ := l2.load (j:=12) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) ((congrFun (sameRead p mem2) (c.actions+8)).trans z.size) put28 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 11 (some (c.actions+8,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 11 ((m2.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at2]; rfl
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 12 m3) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 12 m3) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 12 m3 .x13 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=13) e .x13 (0#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 13 m4) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 13 m4) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 13 m4 .x29 (0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=14) e .x29 (0#64) rfl (by decide) rfl ex4
  refine ⟨m5,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (obs2 (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  refine ⟨l5,?_, ?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
