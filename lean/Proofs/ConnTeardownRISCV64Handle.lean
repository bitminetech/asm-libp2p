import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem generation (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+172))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val41 : (view p t).read64 (c.a.stream r) = x)
    (val43 : (view p t).read64 (c.frame+88) = y) :
    ∃ u, Segment c.base c.caller t (generationEvents c r) u ∧ At c p s u (c.base+188) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x15 = some (word r.free.streams) ∧
      u.regs.get? .x16 = some ((x <<< 32)) ∧
      u.regs.get? .x17 = some ((y ||| (x <<< 32))) := by
  let m43 := t
  have l43 : Live c p s m43 43 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p43_13 : m43.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok43 : c.access (c.a.stream r) 8 := ⟨rfl,(.inr (by simpa [word] using (Args.readWord.streamField r member 0 (by decide) (by decide))))⟩
  have value43 : loadWord p m43 (c.a.stream r) = x := by
    rw [readView]
    simp only [m43,kept_view,store_view e]
    exact val41
  let m44 := advanceRegister c.base 43 m43 .x16 (x)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.a.stream r) (a:=c.a.stream r) (word:=x) e
    (.Regidx 13) (.Regidx 16) 0 .x16 id rfl ok43 (e.readAligned _ _ ok43) (by change c.a.stream r + 0#64 = _; simp)
    (reg13 _ _ ((prepare_read (by decide)).trans p43_13)) value43 put16 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.a.stream r,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p43_13]; simp
  have p44_16 : m44.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ex44 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 44 m44) _ (.Regidx 16) (.Regidx 16) .SLLI (x) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p44_16)) (put16 _ _)
  let m45 := advanceRegister c.base 44 m44 .x16 ((x <<< 32))
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x16 ((x <<< 32)) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have p45_2 : m45.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok45 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value45 : loadWord p m45 (c.frame+88) = y := by
    rw [readView]
    simp only [m45,m44,m43,kept_view,store_view e]
    exact val43
  let m46 := advanceRegister c.base 45 m45 .x17 (y)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=c.frame) (a:=c.frame+88) (word:=y) e
    (.Regidx 2) (.Regidx 17) 88 .x17 id rfl ok45 (e.readAligned _ _ ok45) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p45_2)) value45 put17 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (c.frame+88,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p45_2]; rfl
  have p46_17 : m46.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p46_16 : m46.regs.get? .x16 = some ((x <<< 32)) := by
    simp (disch := decide) only [m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ex46 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 46 m46) _ (.Regidx 17) (.Regidx 16) (.Regidx 17) .OR (y) ((x <<< 32))
    (reg17 _ _ ((prepare_read (by decide)).trans p46_17)) (reg16 _ _ ((prepare_read (by decide)).trans p46_16)) (put17 _ _)
  let m47 := advanceRegister c.base 46 m46 .x17 ((y ||| (x <<< 32)))
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x17 ((y ||| (x <<< 32))) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have fr44 : Same c p s m44 := Same.advance h.frame c.base 43 .x16 (x)
  have fr45 : Same c p s m45 := Same.advance fr44 c.base 44 .x16 ((x <<< 32))
  have fr46 : Same c p s m46 := Same.advance fr45 c.base 45 .x17 (y)
  have fr47 : Same c p s m47 := Same.advance fr46 c.base 46 .x17 ((y ||| (x <<< 32)))
  have mem : view p m47 = (view p t) := by
    simp only [m47,m46,m45,m44,m43,kept_view,store_view e]
  have saved : Slots c s (view p m47) := by
    simp only [mem]
    exact h.saved
  refine ⟨m47,(r43 (r44 (r45 (r46 (.done _))))),⟨⟨l47.stable,fr47,saved⟩,l47.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]

theorem stamp (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+188))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (in6 : t.regs.get? .x16 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (stampEvents c) u ∧ At c p s u (c.base+208) ∧
      (view p u) = ((((view p t).write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m47 := t
  have l47 : Live c p s m47 47 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p47_2 : m47.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have p47_17 : m47.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have ok47 : c.writable (c.frame+224) := (.inl ⟨224,by decide,by decide,by decide,rfl⟩)
  let m48 := storeAdvanced p c.base 47 m47 (c.frame+224) (y)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (ptr:=c.frame) (a:=c.frame+224) (word:=y) e
    (.Regidx 17) (.Regidx 2) 224 rfl ok47 (e.writeAligned _ ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p47_2)) (reg17 _ _ ((prepare_read (by decide)).trans p47_17)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+224,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map fun a => (a+224#64,8)) = _
    rw [p47_2]; rfl
  have p48_16 : m48.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have ex48 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 48 m48) _ (.Regidx 16) (.Regidx 16) .SRLI (x) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p48_16)) (put16 _ _)
  let m49 := advanceRegister c.base 48 m48 .x16 ((x >>> 32))
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x16 ((x >>> 32)) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_2 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have p49_16 : m49.regs.get? .x16 = some ((x >>> 32)) := by
    simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have ok49 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m50 := storeAdvanced p c.base 49 m49 (c.frame+152) ((x >>> 32))
  obtain ⟨h49,l50⟩ := l49.store (j:=50) (ptr:=c.frame) (a:=c.frame+152) (word:=(x >>> 32)) e
    (.Regidx 16) (.Regidx 2) 152 rfl ok49 (e.writeAligned _ ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49_2)) (reg16 _ _ ((prepare_read (by decide)).trans p49_16)) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+152,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p49_2]; rfl
  have ex50 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 50 m50) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 7
    rfl (put16 _ _)
  let m51 := advanceRegister c.base 50 m50 .x16 ((7#64))
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x16 ((7#64)) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_2 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have p51_16 : m51.regs.get? .x16 = some ((7#64)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]
  have ok51 : c.writable (c.frame+232) := (.inl ⟨232,by decide,by decide,by decide,rfl⟩)
  let m52 := storeAdvanced p c.base 51 m51 (c.frame+232) ((7#64))
  obtain ⟨h51,l52⟩ := l51.store (j:=52) (ptr:=c.frame) (a:=c.frame+232) (word:=(7#64)) e
    (.Regidx 16) (.Regidx 2) 232 rfl ok51 (e.writeAligned _ ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p51_2)) (reg16 _ _ ((prepare_read (by decide)).trans p51_16)) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+232,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map fun a => (a+232#64,8)) = _
    rw [p51_2]; rfl
  have fr48 : Same c p s m48 := store_frame e h.frame ok47
  have fr49 : Same c p s m49 := Same.advance fr48 c.base 48 .x16 ((x >>> 32))
  have fr50 : Same c p s m50 := store_frame e fr49 ok49
  have fr51 : Same c p s m51 := Same.advance fr50 c.base 50 .x16 ((7#64))
  have fr52 : Same c p s m52 := store_frame e fr51 ok51
  have mem : view p m52 = ((((view p t).write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) := by
    simp only [m52,m51,m50,m49,m48,m47,kept_view,store_view e]
  have saved : Slots c s (view p m52) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (y)) 152 (by decide) (by decide) (by decide) ((x >>> 32))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨m52,(r47 (r48 (r49 (r50 (r51 (.done _)))))),⟨⟨l52.stable,fr52,saved⟩,l52.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in6,in7]

theorem links (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+208))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val52 : (view p t).read64 (c.a.stream r+112) = r.free.next) :
    ∃ u, Segment c.base c.caller t (linksEvents c r) u ∧ At c p s u (c.base+232) ∧
      (view p u) = ((((view p t).write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x15 = some (word r.free.streams) ∧
      u.regs.get? .x17 = some (r.free.next) := by
  let m52 := t
  have l52 : Live c p s m52 52 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4095
    rfl (put16 _ _)
  let m53 := advanceRegister c.base 52 m52 .x16 ((-1#64))
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x16 ((-1#64)) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_2 : m53.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p53_16 : m53.regs.get? .x16 = some ((-1#64)) := by
    simp (disch := decide) only [m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok53 : c.writable (c.frame+168) := (.inl ⟨168,by decide,by decide,by decide,rfl⟩)
  let m54 := storeAdvanced p c.base 53 m53 (c.frame+168) ((-1#64))
  obtain ⟨h53,l54⟩ := l53.store (j:=54) (ptr:=c.frame) (a:=c.frame+168) (word:=(-1#64)) e
    (.Regidx 16) (.Regidx 2) 168 rfl ok53 (e.writeAligned _ ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p53_2)) (reg16 _ _ ((prepare_read (by decide)).trans p53_16)) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+168,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p53_2]; rfl
  have p54_13 : m54.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok54 : c.access (c.a.stream r+112) 8 := ⟨rfl,(.inr (.streamField r member 112 (by decide) (by decide)))⟩
  have value54 : loadWord p m54 (c.a.stream r+112) = r.free.next := by
    rw [readView]
    simp only [m54,m53,m52,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.stream r+112) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 112 (by decide) (by decide)) hy)))]
    exact val52
  let m55 := advanceRegister c.base 54 m54 .x17 (r.free.next)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.a.stream r) (a:=c.a.stream r+112) (word:=r.free.next) e
    (.Regidx 13) (.Regidx 17) 112 .x17 id rfl ok54 (e.readAligned _ _ ok54) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p54_13)) value54 put17 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.a.stream r+112,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x13).map fun a => (a+112#64,8)) = _
    rw [p54_13]; rfl
  have p55_2 : m55.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p55_17 : m55.regs.get? .x17 = some (r.free.next) := by
    simp (disch := decide) only [m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok55 : c.writable (c.frame+160) := (.inl ⟨160,by decide,by decide,by decide,rfl⟩)
  let m56 := storeAdvanced p c.base 55 m55 (c.frame+160) (r.free.next)
  obtain ⟨h55,l56⟩ := l55.store (j:=56) (ptr:=c.frame) (a:=c.frame+160) (word:=r.free.next) e
    (.Regidx 17) (.Regidx 2) 160 rfl ok55 (e.writeAligned _ ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p55_2)) (reg17 _ _ ((prepare_read (by decide)).trans p55_17)) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+160,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p55_2]; rfl
  have ex56 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 56 m56) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same56 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same56] at ex56
  let m57 := advanceRegister c.base 56 m56 .x16 ((0#64))
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x16 ((0#64)) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have p57_2 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p57_16 : m57.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok57 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m58 := storeAdvanced p c.base 57 m57 (c.frame+112) ((0#64))
  obtain ⟨h57,l58⟩ := l57.store (j:=58) (ptr:=c.frame) (a:=c.frame+112) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 112 rfl ok57 (e.writeAligned _ ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p57_2)) (reg16 _ _ ((prepare_read (by decide)).trans p57_16)) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+112,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p57_2]; rfl
  have fr53 : Same c p s m53 := Same.advance h.frame c.base 52 .x16 ((-1#64))
  have fr54 : Same c p s m54 := store_frame e fr53 ok53
  have fr55 : Same c p s m55 := Same.advance fr54 c.base 54 .x17 (r.free.next)
  have fr56 : Same c p s m56 := store_frame e fr55 ok55
  have fr57 : Same c p s m57 := Same.advance fr56 c.base 56 .x16 ((0#64))
  have fr58 : Same c p s m58 := store_frame e fr57 ok57
  have mem : view p m58 = ((((view p t).write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) := by
    simp only [m58,m57,m56,m55,m54,m53,m52,kept_view,store_view e]
  have saved : Slots c s (view p m58) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) ((-1#64))) 160 (by decide) (by decide) (by decide) (r.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m58,(r52 (r53 (r54 (r55 (r56 (r57 (.done _))))))),⟨⟨l58.stable,fr58,saved⟩,l58.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]


end Libp2p.ConnTeardown.RISCV64
