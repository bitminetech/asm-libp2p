import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_updateCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.updateCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l135 : Live c p s t 135 := f.live e pc
  let m135 := t
  have cond : ¬g.pending < 65536 ∧ ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have ptr135 : m135.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok135 : c.readable ((c.buffers.stream c.q)+80) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 80 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read135 : loadWord p m135 ((c.buffers.stream c.q)+80) = g.pending := by
    rw [sameRead p (show m135.mem = t.mem from rfl)]
    exact md.pending
  let m136 := advanceRegister c.base 135 m135 .x5 (g.pending)
  obtain ⟨h135,l136⟩ := l135.load (j:=136) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+80) (word:=g.pending) e
    (.Regidx 18) (.Regidx 5) 80 .x5 id rfl ok135 (alignRead e ok135) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr135))
    read135 put5 rfl (by decide) rfl
  have r135 : Recorded c (event c.base 135 (some ((c.buffers.stream c.q)+80,8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x18).map (fun y => (y + (80#64),8))) = _
    rw [ptr135]; rfl
  have ex136 := ShellSize.RISCV64.execute_lui (prepared c.base 136 m136) (.Regidx 6) 16 _ (put6 _ _)
  let m137 := advanceRegister c.base 136 m136 .x6 (65536#64)
  obtain ⟨h136,l137⟩ := l136.writeReg (j:=137) e .x6 (65536#64) rfl (by decide) rfl ex136
  have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
  have lhs137 : m137.regs.get? .x5 = some ((g.pending)) := by
    simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs137 : m137.regs.get? .x6 = some ((65536#64)) := by
    simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br137 := branch137 e l137 lhs137 rhs137
  dsimp only at br137
  have test137 : ¬(((g.pending)).toNat < ((65536#64)).toNat) := cond.1
  erw [if_neg test137] at br137
  let m138 := proceed c.base 137 m137
  obtain ⟨h137,l138⟩ := l137.fall (j:=138) e rfl br137
  have r137 : Recorded c (event c.base 137) m137 m138 := h137.recorded rfl
  have lhs138 : m138.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs138 : m138.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex138 := Observed.RISCV64.execute_sub (prepared c.base 138 m138) _ (.Regidx 19) (.Regidx 20) (.Regidx 6) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs138)) (reg19 _ _ ((prepare_read (by decide)).trans rhs138)) (put6 _ _)
  let m139 := advanceRegister c.base 138 m138 .x6 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x6 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  have ex139 := Observed.RISCV64.execute_addi (prepared c.base 139 m139) _ (.Regidx 0) (.Regidx 7) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 139 m139) = .ok 0#64 _ from rfl) (put7 _ _)
  let m140 := advanceRegister c.base 139 m139 .x7 (12#64)
  obtain ⟨h139,l140⟩ := l139.writeReg (j:=140) e .x7 (12#64) rfl (by decide) rfl ex139
  have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
  have lhs140 : m140.regs.get? .x6 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs140 : m140.regs.get? .x7 = some ((12#64)) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br140 := branch140 e l140 lhs140 rhs140
  dsimp only at br140
  have test140 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((12#64)).toNat) := by rw [gap]; exact cond.2
  erw [if_neg test140] at br140
  let m141 := proceed c.base 140 m140
  obtain ⟨h140,l141⟩ := l140.fall (j:=141) e rfl br140
  have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
  have src141 : m141.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex141 := Observed.RISCV64.execute_addi (prepared c.base 141 m141) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src141)) (put10 _ _)
  let m142 := advanceRegister c.base 141 m141 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h141,l142⟩ := l141.writeReg (j:=142) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  have ex142 := Observed.RISCV64.execute_addi (prepared c.base 142 m142) _ (.Regidx 0) (.Regidx 11) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 142 m142) = .ok 0#64 _ from rfl) (put11 _ _)
  let m143 := advanceRegister c.base 142 m142 .x11 (1#64)
  obtain ⟨h142,l143⟩ := l142.writeReg (j:=143) e .x11 (1#64) rfl (by decide) rfl ex142
  have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
  have ex143 := Observed.RISCV64.execute_addi (prepared c.base 143 m143) _ (.Regidx 0) (.Regidx 12) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 143 m143) = .ok 0#64 _ from rfl) (put12 _ _)
  let m144 := advanceRegister c.base 143 m143 .x12 (0#64)
  obtain ⟨h143,l144⟩ := l143.writeReg (j:=144) e .x12 (0#64) rfl (by decide) rfl ex143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have src144 : m144.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex144 := Observed.RISCV64.execute_addi (prepared c.base 144 m144) _ (.Regidx 22) (.Regidx 13) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src144)) (put13 _ _)
  let m145 := advanceRegister c.base 144 m144 .x13 (c.q.id + 0#64)
  obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x13 (c.q.id + 0#64) rfl (by decide) rfl ex144
  have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
  have src145 : m145.regs.get? .x5 = some ((g.pending)) := by
    simp (disch := decide) only [m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex145 := Observed.RISCV64.execute_addi (prepared c.base 145 m145) _ (.Regidx 5) (.Regidx 14) 0 _
    (reg5 _ _ ((prepare_read (by decide)).trans src145)) (put14 _ _)
  let m146 := advanceRegister c.base 145 m145 .x14 ((g.pending) + 0#64)
  obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x14 ((g.pending) + 0#64) rfl (by decide) rfl ex145
  have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
  have ptr146 : m146.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val146 : m146.regs.get? .x11 = some ((1#64)) := by
    simp (disch := decide) only [m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m147 := storeAdvanced p c.base 146 m146 (c.frame+112) ((1#64))
  have ok146 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h146,l147⟩ := l146.store (j:=147) (word:=(1#64)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 11) (.Regidx 2) 112 rfl ok146 (alignWrite e ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr146))
    (reg11 _ _ ((prepare_read (by decide)).trans val146)) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+112,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr146]; rfl
  have prior146 : Delta p c.rest t m146 := (Delta.refl p c.rest t).same rfl
  have delta146 : Delta p c.rest t m147 :=
    (Delta.set e prior146 ok146 (tailWord c 112 (by decide) (by decide)) ((1#64))).same rfl
  have ptr147 : m147.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val147 : m147.regs.get? .x12 = some ((0#64)) := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m148 := storeAdvanced p c.base 147 m147 (c.frame+120) ((0#64))
  have ok147 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h147,l148⟩ := l147.store (j:=148) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok147 (alignWrite e ok147) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr147))
    (reg12 _ _ ((prepare_read (by decide)).trans val147)) rfl
  have r147 : Recorded c (event c.base 147 (some (c.frame+120,8))) m147 m148 := by
    apply h147.recorded
    change event c.base 147 ((m147.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr147]; rfl
  have prior147 : Delta p c.rest t m147 := delta146.same rfl
  have delta147 : Delta p c.rest t m148 :=
    (Delta.set e prior147 ok147 (tailWord c 120 (by decide) (by decide)) ((0#64))).same rfl
  have ptr148 : m148.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val148 : m148.regs.get? .x13 = some ((c.q.id + 0#64)) := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m149 := storeAdvanced p c.base 148 m148 (c.frame+128) ((c.q.id + 0#64))
  have ok148 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h148,l149⟩ := l148.store (j:=149) (word:=(c.q.id + 0#64)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 13) (.Regidx 2) 128 rfl ok148 (alignWrite e ok148) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr148))
    (reg13 _ _ ((prepare_read (by decide)).trans val148)) rfl
  have r148 : Recorded c (event c.base 148 (some (c.frame+128,8))) m148 m149 := by
    apply h148.recorded
    change event c.base 148 ((m148.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr148]; rfl
  have prior148 : Delta p c.rest t m148 := delta147.same rfl
  have delta148 : Delta p c.rest t m149 :=
    (Delta.set e prior148 ok148 (tailWord c 128 (by decide) (by decide)) ((c.q.id + 0#64))).same rfl
  have ptr149 : m149.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val149 : m149.regs.get? .x14 = some (((g.pending) + 0#64)) := by
    simp (disch := decide) only [m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m150 := storeAdvanced p c.base 149 m149 (c.frame+136) (((g.pending) + 0#64))
  have ok149 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h149,l150⟩ := l149.store (j:=150) (word:=((g.pending) + 0#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 14) (.Regidx 2) 136 rfl ok149 (alignWrite e ok149) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr149))
    (reg14 _ _ ((prepare_read (by decide)).trans val149)) rfl
  have r149 : Recorded c (event c.base 149 (some (c.frame+136,8))) m149 m150 := by
    apply h149.recorded
    change event c.base 149 ((m149.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr149]; rfl
  have prior149 : Delta p c.rest t m149 := delta148.same rfl
  have delta149 : Delta p c.rest t m150 :=
    (Delta.set e prior149 ok149 (tailWord c 136 (by decide) (by decide)) (((g.pending) + 0#64))).same rfl
  have ptr150 : m150.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val150 : m150.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m151 := storeAdvanced p c.base 150 m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))
  have ok150 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h150,l151⟩ := l150.store (j:=151) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok150 (alignWrite e ok150) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr150))
    (reg10 _ _ ((prepare_read (by decide)).trans val150)) rfl
  have r150 : Recorded c (event c.base 150 (some (c.frame+160,8))) m150 m151 := by
    apply h150.recorded
    change event c.base 150 ((m150.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr150]; rfl
  have prior150 : Delta p c.rest t m150 := delta149.same rfl
  have delta150 : Delta p c.rest t m151 :=
    (Delta.set e prior150 ok150 (tailWord c 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src151 : m151.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex151 := Observed.RISCV64.execute_addi (prepared c.base 151 m151) _ (.Regidx 2) (.Regidx 10) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src151)) (put10 _ _)
  let m152 := advanceRegister c.base 151 m151 .x10 (c.frame + 112#64)
  obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x10 (c.frame + 112#64) rfl (by decide) rfl ex151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  have src152 : m152.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex152 := Observed.RISCV64.execute_addi (prepared c.base 152 m152) _ (.Regidx 2) (.Regidx 11) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src152)) (put11 _ _)
  let m153 := advanceRegister c.base 152 m152 .x11 (c.frame + 120#64)
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x11 (c.frame + 120#64) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have src153 : m153.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex153 := Observed.RISCV64.execute_addi (prepared c.base 153 m153) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src153)) (put12 _ _)
  let m154 := advanceRegister c.base 153 m153 .x12 (c.frame + 128#64)
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  have src154 : m154.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex154 := Observed.RISCV64.execute_addi (prepared c.base 154 m154) _ (.Regidx 2) (.Regidx 13) 136 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src154)) (put13 _ _)
  let m155 := advanceRegister c.base 154 m154 .x13 (c.frame + 136#64)
  obtain ⟨h154,l155⟩ := l154.writeReg (j:=155) e .x13 (c.frame + 136#64) rfl (by decide) rfl ex154
  have r154 : Recorded c (event c.base 154) m154 m155 := h154.recorded rfl
  have src155 : m155.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex155 := Observed.RISCV64.execute_addi (prepared c.base 155 m155) _ (.Regidx 2) (.Regidx 14) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src155)) (put14 _ _)
  let m156 := advanceRegister c.base 155 m155 .x14 (c.frame + 144#64)
  obtain ⟨h155,l156⟩ := l155.writeReg (j:=156) e .x14 (c.frame + 144#64) rfl (by decide) rfl ex155
  have r155 : Recorded c (event c.base 155) m155 m156 := h155.recorded rfl
  let m157 := enterD156 c.base m156
  obtain ⟨h156,st⟩ := transferD156 e l156
  have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.updateCall,g⟩) m157 :=
    r135 (r136 (r137 (r138 (r139 (r140 (r141 (r142 (r143 (r144 (r145 (r146 (r147 (r148 (r149 (r150 (r151 (r152 (r153 (r154 (r155 (r156 (.done _))))))))))))))))))))))
  have regs : registers c m157 (Edge.dst c.q ⟨.updateCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.updateCall,g⟩ (Job.header (grant c.q g))) m157 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD156 c.base m156).regs.get? .x1 = some (c.base+628)
      rw [enterD156,read_put_other _ _ _ _ (by decide),read_put,linkD156]
    · change m157.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m157.regs.get? .x10 = some (c.frame+112)
      simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m157.regs.get? .x11 = some (c.frame+112+8)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m157.regs.get? .x12 = some (c.frame+112+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal _
      constructor
      · change m157.regs.get? .x13 = some (c.frame+112+24)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
      · change m157.regs.get? .x14 = some (c.frame+112+32)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m157,m156,m155,m154,m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD156_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have back112 : loadWord p m157 (c.frame+112) = (1#64) := by
    erw [sameRead p (show m157.mem = (storeWord p m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok150 112 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m150.mem = (storeWord p m149 (c.frame+136) (((g.pending) + 0#64))).mem from rfl),stackAfter e _ _ ok149 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m149.mem = (storeWord p m148 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok148 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m148.mem = (storeWord p m147 (c.frame+120) ((0#64))).mem from rfl),stackAfter e _ _ ok147 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m147.mem = (storeWord p m146 (c.frame+112) ((1#64))).mem from rfl)]
    exact latest e m146 ok146 ((1#64))
  have back120 : loadWord p m157 (c.frame+120) = (0#64) := by
    erw [sameRead p (show m157.mem = (storeWord p m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok150 120 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m150.mem = (storeWord p m149 (c.frame+136) (((g.pending) + 0#64))).mem from rfl),stackAfter e _ _ ok149 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m149.mem = (storeWord p m148 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok148 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m148.mem = (storeWord p m147 (c.frame+120) ((0#64))).mem from rfl)]
    exact latest e m147 ok147 ((0#64))
  have back128 : loadWord p m157 (c.frame+128) = (c.q.id + 0#64) := by
    erw [sameRead p (show m157.mem = (storeWord p m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok150 128 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m150.mem = (storeWord p m149 (c.frame+136) (((g.pending) + 0#64))).mem from rfl),stackAfter e _ _ ok149 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m149.mem = (storeWord p m148 (c.frame+128) ((c.q.id + 0#64))).mem from rfl)]
    exact latest e m148 ok148 ((c.q.id + 0#64))
  have back136 : loadWord p m157 (c.frame+136) = ((g.pending) + 0#64) := by
    erw [sameRead p (show m157.mem = (storeWord p m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok150 136 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m150.mem = (storeWord p m149 (c.frame+136) (((g.pending) + 0#64))).mem from rfl)]
    exact latest e m149 ok149 (((g.pending) + 0#64))
  have back160 : loadWord p m157 (c.frame+160) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m157.mem = (storeWord p m150 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m150 ok150 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.updateCall,g⟩ (Job.header (grant c.q g))) (loadWord p m157) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp [Record.header,opening,grant,writing]
  have frameOut : Frame c p s m157 := f.more e st (delta150.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.updateCall,g⟩) m157 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((((agree.localStore (localWord e 112 (by decide) (by decide)) ((1#64))).localStore (localWord e 120 (by decide) (by decide)) ((0#64))).localStore (localWord e 128 (by decide) (by decide)) ((c.q.id + 0#64))).localStore (localWord e 136 (by decide) (by decide)) (((g.pending) + 0#64))).localStore (localWord e 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (grant c.q g)) = .header r → loadWord p m157 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back160
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (grant c.q g))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m157,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
