import Proofs.GSSendExtRISCV64Fill
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte byte_congr)
theorem bytesEq (c : Call) (p : Mapping) (s : Machine) :
    bytes c p s =
      writeByte p (writeByte p (writeByte p (writeByte p (allocated c p s) (c.origin+0) 50)
        (c.origin+1) 2) (c.origin+2) 80) (c.origin+3) 1 := by
  simp [bytes,wire,GSRpc.emit,BitVec.add_assoc]

theorem send (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Ready c p s t 14 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q)) :
    ∃ u, Segment c.base c.caller t (fillPhase c c.origin) u ∧ PublishArgs c p s u := by
  let m14 := t
  obtain ⟨l14,sp,mem⟩ := h
  have rd14 : loadWord p m14 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact (pointers e z).1
  have p14 : m14.regs.get? .x2 = some (c.frame) := sp
  have ok14 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  let m15 := advanceRegister c.base 14 m14 .x10 (c.state)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok14 (alignRead e ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p14)) rd14 put10 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+8,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p14]; rfl

  have st15 : m15.regs.get? .x10 = some c.state := advance_known _ _ _ _ _ (by decide)
  have off15 : m15.regs.get? .x12 = some (place c.q) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact off
  have add15 := Observed.RISCV64.execute_add (prepared c.base 15 m15) _
    (.Regidx 12) (.Regidx 10) (.Regidx 12) (c.state) (place c.q)
    (reg10 _ _ ((prepare_read (by decide)).trans st15))
    (reg12 _ _ ((prepare_read (by decide)).trans off15)) (put12 _ _)
  let m16 := advanceRegister c.base 15 m15 .x12 (c.origin)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x12 (c.origin) rfl (by decide) rfl add15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have add16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _
    (.Regidx 0) (.Regidx 13) (50) (0) rfl (put13 _ _)
  let m17 := advanceRegister c.base 16 m16 .x13 (50)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x13 (50) rfl (by decide) rfl add16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x12 = some c.origin := by
    simp (disch := decide) only [m17,m16,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src17 : m17.regs.get? .x13 = some 50#64 := advance_known _ _ _ _ _ (by decide)
  have fit17 : c.payload (c.origin+0) := ⟨0,by decide,rfl⟩
  let m18 := stored c p 17 m17 (c.origin+0) 50
  obtain ⟨h17,l18⟩ := byteWrite e (j:=18) (v:=50) l17 fit17 ptr17 0 rfl (.Regidx 13)
    (reg13 _ _ ((prepare_read (by decide)).trans src17)) rfl rfl nz
  have r17 : Recorded c (event c.base 17 (some (c.origin+0,1))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr17]; rfl
  have mem18 : m18.mem = (writeByte p (allocated c p s) (c.origin+0) 50).mem :=
    byte_congr (a:=c.origin+0) (p:=p) (v:=50) mem
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 0) (.Regidx 13) (2) (0) rfl (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 (2)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (2) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ptr19 : m19.regs.get? .x12 = some c.origin := by
    simp (disch := decide) only [m19,m18,m17,m16,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src19 : m19.regs.get? .x13 = some 2#64 := advance_known _ _ _ _ _ (by decide)
  have fit19 : c.payload (c.origin+1) := ⟨1,by decide,rfl⟩
  let m20 := stored c p 19 m19 (c.origin+1) 2
  obtain ⟨h19,l20⟩ := byteWrite e (j:=20) (v:=2) l19 fit19 ptr19 1 rfl (.Regidx 13)
    (reg13 _ _ ((prepare_read (by decide)).trans src19)) rfl rfl nz
  have r19 : Recorded c (event c.base 19 (some (c.origin+1,1))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x12).map (fun x => (x + 1#64,1))) = _
    rw [ptr19]; rfl
  have mem20 : m20.mem = (writeByte p (writeByte p (allocated c p s) (c.origin+0) 50) (c.origin+1) 2).mem :=
    byte_congr (a:=c.origin+1) (p:=p) (v:=2) mem18
  have add20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _
    (.Regidx 0) (.Regidx 13) (80) (0) rfl (put13 _ _)
  let m21 := advanceRegister c.base 20 m20 .x13 (80)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x13 (80) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ptr21 : m21.regs.get? .x12 = some c.origin := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src21 : m21.regs.get? .x13 = some 80#64 := advance_known _ _ _ _ _ (by decide)
  have fit21 : c.payload (c.origin+2) := ⟨2,by decide,rfl⟩
  let m22 := stored c p 21 m21 (c.origin+2) 80
  obtain ⟨h21,l22⟩ := byteWrite e (j:=22) (v:=80) l21 fit21 ptr21 2 rfl (.Regidx 13)
    (reg13 _ _ ((prepare_read (by decide)).trans src21)) rfl rfl nz
  have r21 : Recorded c (event c.base 21 (some (c.origin+2,1))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x12).map (fun x => (x + 2#64,1))) = _
    rw [ptr21]; rfl
  have mem22 : m22.mem = (writeByte p (writeByte p (writeByte p (allocated c p s) (c.origin+0) 50) (c.origin+1) 2) (c.origin+2) 80).mem :=
    byte_congr (a:=c.origin+2) (p:=p) (v:=80) mem20
  have add22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22) _
    (.Regidx 0) (.Regidx 13) (1) (0) rfl (put13 _ _)
  let m23 := advanceRegister c.base 22 m22 .x13 (1)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x13 (1) rfl (by decide) rfl add22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have ptr23 : m23.regs.get? .x12 = some c.origin := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src23 : m23.regs.get? .x13 = some 1#64 := advance_known _ _ _ _ _ (by decide)
  have fit23 : c.payload (c.origin+3) := ⟨3,by decide,rfl⟩
  let m24 := stored c p 23 m23 (c.origin+3) 1
  obtain ⟨h23,l24⟩ := byteWrite e (j:=24) (v:=1) l23 fit23 ptr23 3 rfl (.Regidx 13)
    (reg13 _ _ ((prepare_read (by decide)).trans src23)) rfl rfl nz
  have r23 : Recorded c (event c.base 23 (some (c.origin+3,1))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x12).map (fun x => (x + 3#64,1))) = _
    rw [ptr23]; rfl
  have mem24 : m24.mem = (writeByte p (writeByte p (writeByte p (writeByte p (allocated c p s) (c.origin+0) 50) (c.origin+1) 2) (c.origin+2) 80) (c.origin+3) 1).mem :=
    byte_congr (a:=c.origin+3) (p:=p) (v:=1) mem22

  have data : m24.mem = (bytes c p s).mem := by rw [bytesEq]; exact mem24
  have rd24 : loadWord p m24 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p data]; exact bytesPeer e z nz
  have p24 : m24.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,arg]
  have ok24 : c.readable (c.input+40) 8 := ⟨rfl,.inr rfl⟩
  let m25 := advanceRegister c.base 24 m24 .x13 (word c.q.push.peer)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok24 (alignRead e ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p24)) rd24 put13 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.input+40,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p24]; rfl
  have ptr25 : m25.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m25,m24,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,p24]
  have src25 : m25.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok25 : c.writable (c.input+8) := w8 c
  let m26 := storeAdvanced p c.base 25 m25 (c.input+8) (word c.q.push.peer)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok25 (alignWrite e ok25) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr25))
    (reg13 _ _ ((prepare_read (by decide)).trans src25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.input+8,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr25]; rfl

  obtain ⟨call,st⟩ := transferPublish e l26
  have r26 : Recorded c (event c.base 26) m26 (enterPublish c.base m26) := call.recorded rfl
  refine ⟨_,r14 ( r15 ( r16 ( r17 ( r18 ( r19 ( r20 ( r21 ( r22 ( r23 ( r24 ( r25 ( r26 ( .done _))))))))))))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq data (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,
    m16,m15,m14,advance_other,stored_other,store_other,advance_known,sp,arg]

end Libp2p.GSSendExt.RISCV64
