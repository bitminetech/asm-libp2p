import Models.RpcSubRISCV64Updates
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem clearWord (e : Boundary c p s)
    (h : At c p s t (c.base+656))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v))
    (in7 : t.regs.get? .x17 = some (0#64))
    (fit164 : c.a.editWord (y)) :
    ∃ u, Segment c.base c.caller t (clearWordEvents c y) u ∧ At c p s u (c.base+668) ∧
      (view p u) = ((view p t).write64 (y) (0#64)) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((y + 8)) ∧
      u.regs.get? .x16 = some ((v - 1)) ∧
      u.regs.get? .x17 = some (0#64) := by
  let m164 := t
  have l164 : Live c p s m164 164 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p164_15 : m164.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6,in7]
  have p164_17 : m164.regs.get? .x17 = some (0#64) := by
    simp (disch := decide) only [m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6,in7]
  have ok164 : c.writable (y) := (.inr fit164)
  let m165 := storeAdvanced p c.base 164 m164 (y) (0#64)
  obtain ⟨h164,l165⟩ := l164.store (j:=165) (ptr:=y) (a:=y) (word:=0#64) e
    (.Regidx 17) (.Regidx 15) 0 rfl ok164 (e.writeAligned _ ok164) (by change y + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p164_15)) (reg17 _ _ ((prepare_read (by decide)).trans p164_17)) rfl
  have r164 : Recorded c (event c.base 164 (some (y,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p164_15]; simp
  have p165_15 : m165.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6,in7]
  have ex165 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 165 m165) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p165_15)) (put15 _ _)
  let m166 := advanceRegister c.base 165 m165 .x15 ((y + 8))
  obtain ⟨h165,l166⟩ := l165.writeReg (j:=166) e .x15 ((y + 8)) rfl (by decide) rfl ex165
  have r165 : Recorded c (event c.base 165) m165 m166 := h165.recorded rfl
  have p166_16 : m166.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m166,m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6,in7]
  have ex166 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 166 m166) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p166_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex166
  let m167 := advanceRegister c.base 166 m166 .x16 ((v - 1))
  obtain ⟨h166,l167⟩ := l166.writeReg (j:=167) e .x16 ((v - 1)) rfl (by decide) rfl ex166
  have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
  have fr165 : Same c p s m165 := store_frame e h.frame ok164
  have fr166 : Same c p s m166 := Same.advance fr165 c.base 165 .x15 ((y + 8))
  have fr167 : Same c p s m167 := Same.advance fr166 c.base 166 .x16 ((v - 1))
  have mem : view p m167 = ((view p t).write64 (y) (0#64)) := by
    simp only [m167,m166,m165,m164,kept_view,store_view e]
  have saved : Slots c s (view p m167) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=y) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit164 y hx))))]
  refine ⟨m167,(r164 (r165 (r166 (.done _)))),⟨⟨l167.stable,fr167,saved⟩,l167.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m167,m166,m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6,in7]


theorem startPublish (e : Boundary c p s)
    (h : At c p s t (c.base+672))
    (in4 : t.regs.get? .x14 = some (x))
    (val171 : (view p t).read64 (c.frame+128) = y) :
    ∃ u, Segment c.base c.caller t (startPublishEvents c) u ∧ At c p s u (c.base+688) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.frame+208) ∧
      u.regs.get? .x15 = some ((x + 32)) ∧
      u.regs.get? .x16 = some (y) := by
  let m168 := t
  have l168 : Live c p s m168 168 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p168_14 : m168.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex168 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 168 m168) _ (.Regidx 14) (.Regidx 15) .ADDI (x) 0
    (reg14 _ _ ((prepare_read (by decide)).trans p168_14)) (put15 _ _)
  have same168 : BehaviourPenalty.RISCV64.immediateResult .ADDI (x) 0 = x := by
    change x + 0#64 = _
    simp
  rw [same168] at ex168
  let m169 := advanceRegister c.base 168 m168 .x15 (x)
  obtain ⟨h168,l169⟩ := l168.writeReg (j:=169) e .x15 (x) rfl (by decide) rfl ex168
  have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
  have p169_15 : m169.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex169 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 169 m169) _ (.Regidx 15) (.Regidx 15) .ADDI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p169_15)) (put15 _ _)
  let m170 := advanceRegister c.base 169 m169 .x15 ((x + 32))
  obtain ⟨h169,l170⟩ := l169.writeReg (j:=170) e .x15 ((x + 32)) rfl (by decide) rfl ex169
  have r169 : Recorded c (event c.base 169) m169 m170 := h169.recorded rfl
  have p170_2 : m170.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex170 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 170 m170) _ (.Regidx 2) (.Regidx 14) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p170_2)) (put14 _ _)
  let m171 := advanceRegister c.base 170 m170 .x14 (c.frame+208)
  obtain ⟨h170,l171⟩ := l170.writeReg (j:=171) e .x14 (c.frame+208) rfl (by decide) rfl ex170
  have r170 : Recorded c (event c.base 170) m170 m171 := h170.recorded rfl
  have p171_2 : m171.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m171,m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok171 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value171 : loadWord p m171 (c.frame+128) = y := by
    rw [readView]
    simp only [m171,m170,m169,m168,kept_view,store_view e]
    exact val171
  let m172 := advanceRegister c.base 171 m171 .x16 (y)
  obtain ⟨h171,l172⟩ := l171.load (j:=172) (ptr:=c.frame) (a:=c.frame+128) (word:=y) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok171 (e.readAligned _ _ ok171) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p171_2)) value171 put16 rfl (by decide) rfl
  have r171 : Recorded c (event c.base 171 (some (c.frame+128,8))) m171 m172 := by
    apply h171.recorded
    change event c.base 171 ((m171.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p171_2]; rfl
  have fr169 : Same c p s m169 := Same.advance h.frame c.base 168 .x15 (x)
  have fr170 : Same c p s m170 := Same.advance fr169 c.base 169 .x15 ((x + 32))
  have fr171 : Same c p s m171 := Same.advance fr170 c.base 170 .x14 (c.frame+208)
  have fr172 : Same c p s m172 := Same.advance fr171 c.base 171 .x16 (y)
  have mem : view p m172 = (view p t) := by
    simp only [m172,m171,m170,m169,m168,kept_view,store_view e]
  have saved : Slots c s (view p m172) := by
    simp only [mem]
    exact h.saved
  refine ⟨m172,(r168 (r169 (r170 (r171 (.done _))))),⟨⟨l172.stable,fr172,saved⟩,l172.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m172,m171,m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem addOne (e : Boundary c p s)
    (h : At c p s t (c.base+712))
    (val180 : (view p t).read64 (c.frame+104) = x)
    (fit179 : c.a.readWord (x+312))
    (val181 : (view p t).read64 (x+312) = y)
    (fit181 : c.a.editWord (x+312)) :
    ∃ u, Segment c.base c.caller t (addOneEvents c x) u ∧ At c p s u (c.base+728) ∧
      (view p u) = ((view p t).write64 (x+312) ((y + 1))) := by
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p178_2 : m178.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok178 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value178 : loadWord p m178 (c.frame+104) = x := by
    rw [readView]
    simp only [m178,kept_view,store_view e]
    exact val180
  let m179 := advanceRegister c.base 178 m178 .x14 (x)
  obtain ⟨h178,l179⟩ := l178.load (j:=179) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 2) (.Regidx 14) 104 .x14 id rfl ok178 (e.readAligned _ _ ok178) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p178_2)) value178 put14 rfl (by decide) rfl
  have r178 : Recorded c (event c.base 178 (some (c.frame+104,8))) m178 m179 := by
    apply h178.recorded
    change event c.base 178 ((m178.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p178_2]; rfl
  have p179_14 : m179.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok179 : c.access (x+312) 8 := ⟨rfl,(.inr fit179)⟩
  have value179 : loadWord p m179 (x+312) = y := by
    rw [readView]
    simp only [m179,m178,kept_view,store_view e]
    exact val181
  let m180 := advanceRegister c.base 179 m179 .x15 (y)
  obtain ⟨h179,l180⟩ := l179.load (j:=180) (ptr:=x) (a:=x+312) (word:=y) e
    (.Regidx 14) (.Regidx 15) 312 .x15 id rfl ok179 (e.readAligned _ _ ok179) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p179_14)) value179 put15 rfl (by decide) rfl
  have r179 : Recorded c (event c.base 179 (some (x+312,8))) m179 m180 := by
    apply h179.recorded
    change event c.base 179 ((m179.regs.get? .x14).map fun a => (a+312#64,8)) = _
    rw [p179_14]; rfl
  have p180_15 : m180.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex180 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 180 m180) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p180_15)) (put15 _ _)
  let m181 := advanceRegister c.base 180 m180 .x15 ((y + 1))
  obtain ⟨h180,l181⟩ := l180.writeReg (j:=181) e .x15 ((y + 1)) rfl (by decide) rfl ex180
  have r180 : Recorded c (event c.base 180) m180 m181 := h180.recorded rfl
  have p181_14 : m181.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m181,m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p181_15 : m181.regs.get? .x15 = some ((y + 1)) := by
    simp (disch := decide) only [m181,m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok181 : c.writable (x+312) := (.inr fit181)
  let m182 := storeAdvanced p c.base 181 m181 (x+312) ((y + 1))
  obtain ⟨h181,l182⟩ := l181.store (j:=182) (ptr:=x) (a:=x+312) (word:=(y + 1)) e
    (.Regidx 15) (.Regidx 14) 312 rfl ok181 (e.writeAligned _ ok181) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p181_14)) (reg15 _ _ ((prepare_read (by decide)).trans p181_15)) rfl
  have r181 : Recorded c (event c.base 181 (some (x+312,8))) m181 m182 := by
    apply h181.recorded
    change event c.base 181 ((m181.regs.get? .x14).map fun a => (a+312#64,8)) = _
    rw [p181_14]; rfl
  have fr179 : Same c p s m179 := Same.advance h.frame c.base 178 .x14 (x)
  have fr180 : Same c p s m180 := Same.advance fr179 c.base 179 .x15 (y)
  have fr181 : Same c p s m181 := Same.advance fr180 c.base 180 .x15 ((y + 1))
  have fr182 : Same c p s m182 := store_frame e fr181 ok181
  have mem : view p m182 = ((view p t).write64 (x+312) ((y + 1))) := by
    simp only [m182,m181,m180,m179,m178,kept_view,store_view e]
  have saved : Slots c s (view p m182) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+312) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit181 y hx))))]
  refine ⟨m182,(r178 (r179 (r180 (r181 (.done _))))),⟨⟨l182.stable,fr182,saved⟩,l182.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m182,m181,m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem setFlags (e : Boundary c p s)
    (h : At c p s t (c.base+728))
    (val185 : (view p t).read64 (c.frame+96) = x)
    (fit183 : c.a.readWord (x))
    (val186 : (view p t).read64 (x) = y)
    (val188 : (view p t).read64 (c.frame+80) = v)
    (fit188 : c.a.editWord (x)) :
    ∃ u, Segment c.base c.caller t (setFlagsEvents c x) u ∧ At c p s u (c.base+756) ∧
      (view p u) = ((view p t).write64 (x) ((((y &&& (-25)) ||| v) ||| 1))) := by
  let m182 := t
  have l182 : Live c p s m182 182 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p182_2 : m182.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok182 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value182 : loadWord p m182 (c.frame+96) = x := by
    rw [readView]
    simp only [m182,kept_view,store_view e]
    exact val185
  let m183 := advanceRegister c.base 182 m182 .x15 (x)
  obtain ⟨h182,l183⟩ := l182.load (j:=183) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 15) 96 .x15 id rfl ok182 (e.readAligned _ _ ok182) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p182_2)) value182 put15 rfl (by decide) rfl
  have r182 : Recorded c (event c.base 182 (some (c.frame+96,8))) m182 m183 := by
    apply h182.recorded
    change event c.base 182 ((m182.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p182_2]; rfl
  have p183_15 : m183.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok183 : c.access (x) 8 := ⟨rfl,(.inr fit183)⟩
  have value183 : loadWord p m183 (x) = y := by
    rw [readView]
    simp only [m183,m182,kept_view,store_view e]
    exact val186
  let m184 := advanceRegister c.base 183 m183 .x16 (y)
  obtain ⟨h183,l184⟩ := l183.load (j:=184) (ptr:=x) (a:=x) (word:=y) e
    (.Regidx 15) (.Regidx 16) 0 .x16 id rfl ok183 (e.readAligned _ _ ok183) (by change x + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p183_15)) value183 put16 rfl (by decide) rfl
  have r183 : Recorded c (event c.base 183 (some (x,8))) m183 m184 := by
    apply h183.recorded
    change event c.base 183 ((m183.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p183_15]; simp
  have p184_16 : m184.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex184 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 184 m184) _ (.Regidx 16) (.Regidx 16) .ANDI (y) 4071
    (reg16 _ _ ((prepare_read (by decide)).trans p184_16)) (put16 _ _)
  let m185 := advanceRegister c.base 184 m184 .x16 ((y &&& (-25)))
  obtain ⟨h184,l185⟩ := l184.writeReg (j:=185) e .x16 ((y &&& (-25))) rfl (by decide) rfl ex184
  have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
  have p185_2 : m185.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok185 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value185 : loadWord p m185 (c.frame+80) = v := by
    rw [readView]
    simp only [m185,m184,m183,m182,kept_view,store_view e]
    exact val188
  let m186 := advanceRegister c.base 185 m185 .x17 (v)
  obtain ⟨h185,l186⟩ := l185.load (j:=186) (ptr:=c.frame) (a:=c.frame+80) (word:=v) e
    (.Regidx 2) (.Regidx 17) 80 .x17 id rfl ok185 (e.readAligned _ _ ok185) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p185_2)) value185 put17 rfl (by decide) rfl
  have r185 : Recorded c (event c.base 185 (some (c.frame+80,8))) m185 m186 := by
    apply h185.recorded
    change event c.base 185 ((m185.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p185_2]; rfl
  have p186_16 : m186.regs.get? .x16 = some ((y &&& (-25))) := by
    simp (disch := decide) only [m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p186_17 : m186.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex186 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 186 m186) _ (.Regidx 16) (.Regidx 17) (.Regidx 16) .OR ((y &&& (-25))) (v)
    (reg16 _ _ ((prepare_read (by decide)).trans p186_16)) (reg17 _ _ ((prepare_read (by decide)).trans p186_17)) (put16 _ _)
  let m187 := advanceRegister c.base 186 m186 .x16 (((y &&& (-25)) ||| v))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x16 (((y &&& (-25)) ||| v)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have p187_16 : m187.regs.get? .x16 = some (((y &&& (-25)) ||| v)) := by
    simp (disch := decide) only [m187,m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex187 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 187 m187) _ (.Regidx 16) (.Regidx 16) .ORI (((y &&& (-25)) ||| v)) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p187_16)) (put16 _ _)
  let m188 := advanceRegister c.base 187 m187 .x16 ((((y &&& (-25)) ||| v) ||| 1))
  obtain ⟨h187,l188⟩ := l187.writeReg (j:=188) e .x16 ((((y &&& (-25)) ||| v) ||| 1)) rfl (by decide) rfl ex187
  have r187 : Recorded c (event c.base 187) m187 m188 := h187.recorded rfl
  have p188_15 : m188.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m188,m187,m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p188_16 : m188.regs.get? .x16 = some ((((y &&& (-25)) ||| v) ||| 1)) := by
    simp (disch := decide) only [m188,m187,m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok188 : c.writable (x) := (.inr fit188)
  let m189 := storeAdvanced p c.base 188 m188 (x) ((((y &&& (-25)) ||| v) ||| 1))
  obtain ⟨h188,l189⟩ := l188.store (j:=189) (ptr:=x) (a:=x) (word:=(((y &&& (-25)) ||| v) ||| 1)) e
    (.Regidx 16) (.Regidx 15) 0 rfl ok188 (e.writeAligned _ ok188) (by change x + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p188_15)) (reg16 _ _ ((prepare_read (by decide)).trans p188_16)) rfl
  have r188 : Recorded c (event c.base 188 (some (x,8))) m188 m189 := by
    apply h188.recorded
    change event c.base 188 ((m188.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p188_15]; simp
  have fr183 : Same c p s m183 := Same.advance h.frame c.base 182 .x15 (x)
  have fr184 : Same c p s m184 := Same.advance fr183 c.base 183 .x16 (y)
  have fr185 : Same c p s m185 := Same.advance fr184 c.base 184 .x16 ((y &&& (-25)))
  have fr186 : Same c p s m186 := Same.advance fr185 c.base 185 .x17 (v)
  have fr187 : Same c p s m187 := Same.advance fr186 c.base 186 .x16 (((y &&& (-25)) ||| v))
  have fr188 : Same c p s m188 := Same.advance fr187 c.base 187 .x16 ((((y &&& (-25)) ||| v) ||| 1))
  have fr189 : Same c p s m189 := store_frame e fr188 ok188
  have mem : view p m189 = ((view p t).write64 (x) ((((y &&& (-25)) ||| v) ||| 1))) := by
    simp only [m189,m188,m187,m186,m185,m184,m183,m182,kept_view,store_view e]
  have saved : Slots c s (view p m189) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit188 y hx))))]
  refine ⟨m189,(r182 (r183 (r184 (r185 (r186 (r187 (r188 (.done _)))))))),⟨⟨l189.stable,fr189,saved⟩,l189.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
