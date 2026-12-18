import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64Words
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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

theorem step_takeCall (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.takeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l130 : Live c p s t 130 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) at k19
  let m130 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬g.room c.q < 17 := ok.2
  have valid : Ready c.q g := e.valid _ _ path
  obtain ⟨headEq,headNe,_,_⟩ := headFacts valid queue
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have extra : t.regs.get? .x24 = some (amount c.q g h) := ext
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have shift : (c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) &&& 7#64 = word (take c.q g h).shift := by
    rw [Addresses.pos]
    exact bodyShift e.actionAligned
  have off : c.buffers.stream c.q - c.state = word c.q.slot := by
    change c.state + word c.q.slot - c.state = _
    bv_omega
  have src130 : m130.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex130 := Observed.RISCV64.execute_addi (prepared c.base 130 m130) _ (.Regidx 18) (.Regidx 10) 0 _
    (reg18 _ _ ((prepare_read (by decide)).trans src130)) (put10 _ _)
  let m131 := advanceRegister c.base 130 m130 .x10 ((c.buffers.stream c.q) + 0#64)
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x10 ((c.buffers.stream c.q) + 0#64) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have src131 : m131.regs.get? .x19 = some ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h))) := by
    simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex131 := Observed.RISCV64.execute_addi (prepared c.base 131 m131) _ (.Regidx 19) (.Regidx 11) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src131)) (put11 _ _)
  let m132 := advanceRegister c.base 131 m131 .x11 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64)
  obtain ⟨h131,l132⟩ := l131.writeReg (j:=132) e .x11 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) rfl (by decide) rfl ex131
  have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
  have src132 : m132.regs.get? .x24 = some ((amount c.q g h)) := by
    simp (disch := decide) only [m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex132 := Observed.RISCV64.execute_addi (prepared c.base 132 m132) _ (.Regidx 24) (.Regidx 12) 0 _
    (reg24 _ _ ((prepare_read (by decide)).trans src132)) (put12 _ _)
  let m133 := advanceRegister c.base 132 m132 .x12 ((amount c.q g h) + 0#64)
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x12 ((amount c.q g h) + 0#64) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have ptr133 : m133.regs.get? .x10 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ok133 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read133 : loadWord p m133 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m133.mem = t.mem from rfl)]
    exact md.head
  let m134 := advanceRegister c.base 133 m133 .x5 (g.head)
  obtain ⟨h133,l134⟩ := l133.load (j:=134) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 10) (.Regidx 5) 88 .x5 id rfl ok133 (alignRead e ok133) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr133))
    read133 put5 rfl (by decide) rfl
  have r133 : Recorded c (event c.base 133 (some ((c.buffers.stream c.q)+88,8))) m133 m134 := by
    apply h133.recorded
    change event c.base 133 ((m133.regs.get? .x10).map (fun y => (y + (88#64),8))) = _
    rw [ptr133]; rfl
  have lhs134 : m134.regs.get? .x10 = some (((c.buffers.stream c.q) + 0#64)) := by
    simp (disch := decide) only [m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have rhs134 : m134.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex134 := Observed.RISCV64.execute_sub (prepared c.base 134 m134) _ (.Regidx 25) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs134)) (reg25 _ _ ((prepare_read (by decide)).trans rhs134)) (put10 _ _)
  let m135 := advanceRegister c.base 134 m134 .x10 (((c.buffers.stream c.q) + 0#64) - c.state)
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x10 (((c.buffers.stream c.q) + 0#64) - c.state) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  have src135 : m135.regs.get? .x11 = some (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64)) := by
    simp (disch := decide) only [m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex135 := ShellSize.RISCV64.execute_andi (prepared c.base 135 m135) _ (.Regidx 11) (.Regidx 6) 7 _
    (reg11 _ _ ((prepare_read (by decide)).trans src135)) (put6 _ _)
  let m136 := advanceRegister c.base 135 m135 .x6 (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64)
  obtain ⟨h135,l136⟩ := l135.writeReg (j:=136) e .x6 (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64) rfl (by decide) rfl ex135
  have r135 : Recorded c (event c.base 135) m135 m136 := h135.recorded rfl
  have ptr136 : m136.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have val136 : m136.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  let m137 := storeAdvanced p c.base 136 m136 (c.frame+144) ((g.head))
  have ok136 : c.writable (c.frame+144) := .inl ⟨144,by decide,by decide,rfl⟩
  obtain ⟨h136,l137⟩ := l136.store (j:=137) (word:=(g.head)) (ptr:=c.frame) (a:=c.frame+144) e
    (.Regidx 5) (.Regidx 2) 144 rfl ok136 (alignWrite e ok136) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr136))
    (reg5 _ _ ((prepare_read (by decide)).trans val136)) rfl
  have r136 : Recorded c (event c.base 136 (some (c.frame+144,8))) m136 m137 := by
    apply h136.recorded
    change event c.base 136 ((m136.regs.get? .x2).map (fun y => (y + (144#64),8))) = _
    rw [ptr136]; rfl
  have prior136 : Delta p c.rest t m136 := (Delta.refl p c.rest t).same rfl
  have delta136 : Delta p c.rest t m137 :=
    (Delta.set e prior136 ok136 (tailWord c 144 (by decide) (by decide)) ((g.head))).same rfl
  have ptr137 : m137.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have val137 : m137.regs.get? .x12 = some (((amount c.q g h) + 0#64)) := by
    simp (disch := decide) only [m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  let m138 := storeAdvanced p c.base 137 m137 (c.frame+152) (((amount c.q g h) + 0#64))
  have ok137 : c.writable (c.frame+152) := .inl ⟨152,by decide,by decide,rfl⟩
  obtain ⟨h137,l138⟩ := l137.store (j:=138) (word:=((amount c.q g h) + 0#64)) (ptr:=c.frame) (a:=c.frame+152) e
    (.Regidx 12) (.Regidx 2) 152 rfl ok137 (alignWrite e ok137) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr137))
    (reg12 _ _ ((prepare_read (by decide)).trans val137)) rfl
  have r137 : Recorded c (event c.base 137 (some (c.frame+152,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x2).map (fun y => (y + (152#64),8))) = _
    rw [ptr137]; rfl
  have prior137 : Delta p c.rest t m137 := delta136.same rfl
  have delta137 : Delta p c.rest t m138 :=
    (Delta.set e prior137 ok137 (tailWord c 152 (by decide) (by decide)) (((amount c.q g h) + 0#64))).same rfl
  have ptr138 : m138.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have val138 : m138.regs.get? .x10 = some ((((c.buffers.stream c.q) + 0#64) - c.state)) := by
    simp (disch := decide) only [m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  let m139 := storeAdvanced p c.base 138 m138 (c.frame+160) ((((c.buffers.stream c.q) + 0#64) - c.state))
  have ok138 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h138,l139⟩ := l138.store (j:=139) (word:=(((c.buffers.stream c.q) + 0#64) - c.state)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok138 (alignWrite e ok138) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr138))
    (reg10 _ _ ((prepare_read (by decide)).trans val138)) rfl
  have r138 : Recorded c (event c.base 138 (some (c.frame+160,8))) m138 m139 := by
    apply h138.recorded
    change event c.base 138 ((m138.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr138]; rfl
  have prior138 : Delta p c.rest t m138 := delta137.same rfl
  have delta138 : Delta p c.rest t m139 :=
    (Delta.set e prior138 ok138 (tailWord c 160 (by decide) (by decide)) ((((c.buffers.stream c.q) + 0#64) - c.state))).same rfl
  have ptr139 : m139.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have val139 : m139.regs.get? .x6 = some ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64)) := by
    simp (disch := decide) only [m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  let m140 := storeAdvanced p c.base 139 m139 (c.frame+168) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))
  have ok139 : c.writable (c.frame+168) := .inl ⟨168,by decide,by decide,rfl⟩
  obtain ⟨h139,l140⟩ := l139.store (j:=140) (word:=(((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64)) (ptr:=c.frame) (a:=c.frame+168) e
    (.Regidx 6) (.Regidx 2) 168 rfl ok139 (alignWrite e ok139) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr139))
    (reg6 _ _ ((prepare_read (by decide)).trans val139)) rfl
  have r139 : Recorded c (event c.base 139 (some (c.frame+168,8))) m139 m140 := by
    apply h139.recorded
    change event c.base 139 ((m139.regs.get? .x2).map (fun y => (y + (168#64),8))) = _
    rw [ptr139]; rfl
  have prior139 : Delta p c.rest t m139 := delta138.same rfl
  have delta139 : Delta p c.rest t m140 :=
    (Delta.set e prior139 ok139 (tailWord c 168 (by decide) (by decide)) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))).same rfl
  have src140 : m140.regs.get? .x11 = some (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64)) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex140 := ShellSize.RISCV64.execute_andi (prepared c.base 140 m140) _ (.Regidx 11) (.Regidx 12) 4088 _
    (reg11 _ _ ((prepare_read (by decide)).trans src140)) (put12 _ _)
  let m141 := advanceRegister c.base 140 m140 .x12 (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 18446744073709551608#64)
  obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x12 (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 18446744073709551608#64) rfl (by decide) rfl ex140
  have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
  have src141 : m141.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex141 := Observed.RISCV64.execute_addi (prepared c.base 141 m141) _ (.Regidx 25) (.Regidx 10) 0 _
    (reg25 _ _ ((prepare_read (by decide)).trans src141)) (put10 _ _)
  let m142 := advanceRegister c.base 141 m141 .x10 (c.state + 0#64)
  obtain ⟨h141,l142⟩ := l141.writeReg (j:=142) e .x10 (c.state + 0#64) rfl (by decide) rfl ex141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  have src142 : m142.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra] <;> rfl
  have ex142 := Observed.RISCV64.execute_addi (prepared c.base 142 m142) _ (.Regidx 2) (.Regidx 11) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src142)) (put11 _ _)
  let m143 := advanceRegister c.base 142 m142 .x11 (c.frame + 144#64)
  obtain ⟨h142,l143⟩ := l142.writeReg (j:=143) e .x11 (c.frame + 144#64) rfl (by decide) rfl ex142
  have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
  let m144 := enterD143 c.base m143
  obtain ⟨h143,st⟩ := transferD143 e l143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.takeCall h xs,g⟩) m144 :=
    r130 (r131 (r132 (r133 (r134 (r135 (r136 (r137 (r138 (r139 (r140 (r141 (r142 (r143 (.done _))))))))))))))
  have regs : registers c m144 (Edge.dst c.q ⟨.takeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (payload c.q g h) (take c.q g h))) m144 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD143 c.base m143).regs.get? .x1 = some (c.base+576)
      rw [enterD143,read_put_other _ _ _ _ (by decide),read_put,linkD143]
    · change m144.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m144.regs.get? .x10 = some (c.state)
      simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m144.regs.get? .x11 = some (c.frame+144)
      simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro pos t he; cases he
      change m144.regs.get? .x12 = some ((c.actions+payload c.q g h) &&& (-8))
      simp (disch := decide) only [m144,m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD143_other,sp,k9,k18,k19,k20,k21,k22,k25,k26,extra,payload,Addresses.pos,Call.buffers,BitVec.add_assoc] <;> rfl
  have back144 : loadWord p m144 (c.frame+144) = (g.head) := by
    erw [sameRead p (show m144.mem = (storeWord p m139 (c.frame+168) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))).mem from rfl),stackAfter e _ _ ok139 144 168 (by decide) (by decide) rfl]
    erw [sameRead p (show m139.mem = (storeWord p m138 (c.frame+160) ((((c.buffers.stream c.q) + 0#64) - c.state))).mem from rfl),stackAfter e _ _ ok138 144 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m138.mem = (storeWord p m137 (c.frame+152) (((amount c.q g h) + 0#64))).mem from rfl),stackAfter e _ _ ok137 144 152 (by decide) (by decide) rfl]
    rw [sameRead p (show m137.mem = (storeWord p m136 (c.frame+144) ((g.head))).mem from rfl)]
    exact latest e m136 ok136 ((g.head))
  have back152 : loadWord p m144 (c.frame+152) = ((amount c.q g h) + 0#64) := by
    erw [sameRead p (show m144.mem = (storeWord p m139 (c.frame+168) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))).mem from rfl),stackAfter e _ _ ok139 152 168 (by decide) (by decide) rfl]
    erw [sameRead p (show m139.mem = (storeWord p m138 (c.frame+160) ((((c.buffers.stream c.q) + 0#64) - c.state))).mem from rfl),stackAfter e _ _ ok138 152 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m138.mem = (storeWord p m137 (c.frame+152) (((amount c.q g h) + 0#64))).mem from rfl)]
    exact latest e m137 ok137 (((amount c.q g h) + 0#64))
  have back160 : loadWord p m144 (c.frame+160) = (((c.buffers.stream c.q) + 0#64) - c.state) := by
    erw [sameRead p (show m144.mem = (storeWord p m139 (c.frame+168) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))).mem from rfl),stackAfter e _ _ ok139 160 168 (by decide) (by decide) rfl]
    rw [sameRead p (show m139.mem = (storeWord p m138 (c.frame+160) ((((c.buffers.stream c.q) + 0#64) - c.state))).mem from rfl)]
    exact latest e m138 ok138 ((((c.buffers.stream c.q) + 0#64) - c.state))
  have back168 : loadWord p m144 (c.frame+168) = (((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64) := by
    rw [sameRead p (show m144.mem = (storeWord p m139 (c.frame+168) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))).mem from rfl)]
    exact latest e m139 ok139 ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))
  have pack : packed (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (payload c.q g h) (take c.q g h))) (loadWord p m144) c.buffers.args := by
    simp only [BitVec.add_zero] at back160 back168
    rw [off] at back160
    rw [shift] at back168
    simp [BitVec.add_zero] at back144 back152 back160 back168
    simp [packed,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,reset,closing,opening,writing,
      take,payload,headEq,shift,off,back144,back152,back160,back168,BitVec.ofNat_toNat,word,BitVec.setWidth_eq,BitVec.reduceOfNat]
  have frameOut : Frame c p s m144 := f.more e st (delta139.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.takeCall h xs,g⟩) m144 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) ((((agree.localStore (localWord e 144 (by decide) (by decide)) ((g.head))).localStore (localWord e 152 (by decide) (by decide)) (((amount c.q g h) + 0#64))).localStore (localWord e 160 (by decide) (by decide)) ((((c.buffers.stream c.q) + 0#64) - c.state))).localStore (localWord e 168 (by decide) (by decide)) ((((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) &&& 7#64))) rfl
  have pos : ∀ r, (Job.consume (payload c.q g h) (take c.q g h)) = .header r → loadWord p m144 (c.buffers.args+64) = c.buffers.pos c.q g := by
    intro r eq
    cases eq
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.consume (payload c.q g h) (take c.q g h))) rfl frameOut regs args pack pos (by intro eq; cases eq) same
  exact ⟨u,⟨m144,seg,call⟩,next⟩

end Libp2p.MplexEmit.RISCV64
