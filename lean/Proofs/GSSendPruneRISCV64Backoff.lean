import Proofs.GSSendPruneRISCV64CopyRun
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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



open GSRpc (emit writes)
open MsPut.RISCV64 (writeByte byte_congr)
theorem startSeconds (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {a : Word} {m : Machine} (h : Queued c p s t a m)
    (delta : Delta p c.payload (allocated c p s) m) (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeBackoff c a) u ∧
      Writing c p s u 74 (a+1) c.q.seconds (writeByte p m a 24) := by
  let m69 := t
  obtain ⟨l69,sp,arg,xreg,state,mem⟩ := h
  have add69 := Observed.RISCV64.execute_addi (prepared c.base 69 m69) _
    (.Regidx 0) (.Regidx 14) (24) (0) rfl (put14 _ _)
  let m70 := advanceRegister c.base 69 m69 .x14 (24)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x14 (24) rfl (by decide) rfl add69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have ptr70 : m70.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
  have src70 : m70.regs.get? .x14 = some (24) := advance_known _ _ _ _ _ (by decide)
  let m71 := stored c p 70 m70 a (24)
  obtain ⟨h70,l71⟩ := byteWrite e (j:=71) (v:=24) l70 fit ptr70 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src70)) rfl rfl nz
  have r70 : Recorded c (event c.base 70 (some (a,1))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr70];simp
  have v71 : m71.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
  have add71 := Observed.RISCV64.execute_addi (prepared c.base 71 m71) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v71)) (put12 _ _)
  let m72 := advanceRegister c.base 71 m71 .x12 (a+1)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x12 (a+1) rfl (by decide) rfl add71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have d := delta.byte fit 24
  have same : m72.mem = (writeByte p m a 24).mem := byte_congr (a:=a) (p:=p) (v:=24) mem
  have rd72 : loadWord p m72 (c.input+64) = c.q.seconds :=
    readSeconds e z nz (d.same same)
  have p72 : m72.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,arg]
  have ok72 : c.readable (c.input+64) 8 := ⟨rfl,(.inr (.inr (.inr rfl)))⟩
  let m73 := advanceRegister c.base 72 m72 .x14 (c.q.seconds)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=c.input) (a:=c.input+64) (word:=c.q.seconds) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok72 (alignRead e ok72) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p72)) rd72 put14 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.input+64,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p72]; rfl
  have add73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m74 := advanceRegister c.base 73 m73 .x16 (128)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x16 (128) rfl (by decide) rfl add73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  refine ⟨m74,r69 ( r70 ( r71 ( r72 ( r73 ( .done _))))),⟨l74,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m74,m73,m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,sp,arg,state]
theorem backoffLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 74 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (backoffLast c a) u ∧
      Writing c p s u 82 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m74 := t
  obtain ⟨l74,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch74 e l74 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m80 := redirect c.base 74 80 m74
  obtain ⟨h74,l80⟩ := l74.taken (j:=80) e ex
  have r74 : Recorded c (event c.base 74) m74 m80 := h74.recorded rfl
  have ptr80 : m80.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m80,m74,sp,arg,xreg,state,value,limit]
  have src80 : m80.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m80,m74,sp,arg,xreg,state,value,limit]
  let m81 := stored c p 80 m80 a ((w).truncate 8)
  obtain ⟨h80,l81⟩ := byteWrite e (j:=81) (v:=w) l80 fit ptr80 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src80)) rfl rfl nz
  have r80 : Recorded c (event c.base 80 (some (a,1))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr80]; simp
  have v81 : m81.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m81,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m80,m74,sp,arg,xreg,state,value,limit]
  have add81 := Observed.RISCV64.execute_addi (prepared c.base 81 m81) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v81)) (put12 _ _)
  let m82 := advanceRegister c.base 81 m81 .x12 (a+1)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x12 (a+1) rfl (by decide) rfl add81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  refine ⟨m82,r74 (r80 ( r81 ( .done _))),⟨l82,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m82,m81,m80,m74,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem backoffMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 74 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (backoffMore c a) u ∧
      Writing c p s u 74 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m74 := t
  obtain ⟨l74,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch74 e l74 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m75 := proceed c.base 74 m74
  obtain ⟨h74,l75⟩ := l74.fall (j:=75) e rfl ex
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have val : m75.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 75 m75) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m76 := advanceRegister c.base 75 m75 .x15 (w ||| 128)
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have ptr76 : m76.regs.get? .x12 = some a := by
    simp (disch := decide) only [m76,m75,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m74,sp,arg,xreg,state,value,limit]
  have src76 : m76.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m76,m75,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m74,sp,arg,xreg,state,value,limit]
  let m77 := stored c p 76 m76 a (((w ||| 128)).truncate 8)
  obtain ⟨h76,l77⟩ := byteWrite e (j:=77) (v:=(w ||| 128)) l76 fit ptr76 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src76)) rfl rfl nz
  have r76 : Recorded c (event c.base 76 (some (a,1))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr76]; simp
  have v77 : m77.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m77,m76,m75,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m74,sp,arg,xreg,state,value,limit]
  have add77 := Observed.RISCV64.execute_addi (prepared c.base 77 m77) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v77)) (put12 _ _)
  let m78 := advanceRegister c.base 77 m77 .x12 (a+1)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x12 (a+1) rfl (by decide) rfl add77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have v78 : m78.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m78,m77,m76,m75,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m74,sp,arg,xreg,state,value,limit]
  have ex78 := execute_srli (prepared c.base 78 m78) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v78)) (put14 _ _)
  let m79 := advanceRegister c.base 78 m78 .x14 (w >>> 7)
  obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x14 (w >>> 7) rfl (by decide) rfl ex78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
  let m80 := redirect c.base 79 74 m79
  obtain ⟨h79,l80⟩ := l79.taken (j:=74) e (branch79 e l79)
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  refine ⟨m80,r74 ( r75 ( r76 ( r77 ( r78 ( r79 ( .done _)))))),⟨l80,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m80,m79,m78,m77,m76,m75,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m74,sp,arg,xreg,state,value,limit]

theorem backoffEmit (e : Boundary c p s) (nz : place c.q ≠ 0)
    {a w : Word} {m : Machine} {xs : List Byte} (enc : GSRpc.Encoding w xs)
    (h : Writing c p s t 74 a w m) (can : ∀ j < xs.length, c.payload (a+word j)) :
    ∃ u y, Segment c.base c.caller t (writes (backoffMore c) (backoffLast c) a xs.length) u ∧
      Writing c p s u 82 (a+word xs.length) y (emit (writeByte p) a m xs) := by
  induction enc generalizing t a m with
  | last w small =>
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := backoffLastRun e nz h first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := backoffMoreRun e nz h first large
    have rest : ∀ j < tail.length, c.payload (a+1+word j) := by
      intro j hj
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + j) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done


end Libp2p.GSSendPrune.RISCV64
