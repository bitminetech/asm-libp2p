import Proofs.GSSendSubRISCV64CopyRun
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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



open GSRpc (emit)
open MsPut.RISCV64 (writeByte byte_congr)
structure AtOption (c : Call) (p : Mapping) (s t : Machine) (i : Fin 91) (a : Word) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  mem : t.mem = (m).mem


theorem wantRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {a : Word} {m : Machine} (h : AtOption c p s t 69 a m)
    (d : Delta p c.payload (allocated c p s) m)
    (out : Offsets c.state c.q a (optionBytes 3 (wants c.q)).length) :
    ∃ u, Segment c.base c.caller t (wantCheck c ++ (if wants c.q then wantWrite c a else [])) u ∧
      AtOption c p s u 76 (a+word (optionBytes 3 (wants c.q)).length) (emit (writeByte p) a m (optionBytes 3 (wants c.q))) := by
  let m69 := t
  obtain ⟨l69,sp,arg,xreg,state,mem⟩ := h
  have rd69 : loadWord p m69 (c.input+64) = flag (wants c.q) :=
    readWants e z nz (d.same mem)
  rw [wantBytes] at out ⊢
  cases hv : wants c.q
  · rw [hv] at rd69 out
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,emit] at out rd69 ⊢
    have p69 : m69.regs.get? .x11 = some (c.input) := arg
    have ok69 : c.readable (c.input+64) 8 := ⟨rfl,(.inr (.inr (.inr (.inl rfl))))⟩
    let m70 := advanceRegister c.base 69 m69 .x14 (0)
    obtain ⟨h69,l70⟩ := l69.load (j:=70) (ptr:=c.input) (a:=c.input+64) (word:=0) e
      (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok69 (alignRead e ok69) rfl
      (reg11 _ _ ((prepare_read (by decide)).trans p69)) rd69 put14 rfl (by decide) rfl
    have r69 : Recorded c (event c.base 69 (some (c.input+64,8))) m69 m70 := by
      apply h69.recorded
      change event c.base 69 ((m69.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
      rw [p69]; rfl
    have left : m70.regs.get? .x14 = some (0) := advance_known _ _ _ _ _ (by decide)
    have ex := branch70 e l70 left
    dsimp only at ex
    rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
    let m71 := redirect c.base 70 76 m70
    obtain ⟨h70,l71⟩ := l70.taken (j:=76) e ex
    have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨m71,r69 ( r70 ( .done _)),⟨l71,?_, ?_, ?_, ?_, mem⟩⟩
    all_goals simp (disch := decide) only [m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,sp,arg,xreg,state]
  · rw [hv] at rd69 out
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,emit] at out rd69 ⊢
    have p69 : m69.regs.get? .x11 = some (c.input) := arg
    have ok69 : c.readable (c.input+64) 8 := ⟨rfl,(.inr (.inr (.inr (.inl rfl))))⟩
    let m70 := advanceRegister c.base 69 m69 .x14 (1)
    obtain ⟨h69,l70⟩ := l69.load (j:=70) (ptr:=c.input) (a:=c.input+64) (word:=1) e
      (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok69 (alignRead e ok69) rfl
      (reg11 _ _ ((prepare_read (by decide)).trans p69)) rd69 put14 rfl (by decide) rfl
    have r69 : Recorded c (event c.base 69 (some (c.input+64,8))) m69 m70 := by
      apply h69.recorded
      change event c.base 69 ((m69.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
      rw [p69]; rfl
    have left : m70.regs.get? .x14 = some (1) := advance_known _ _ _ _ _ (by decide)
    have ex := branch70 e l70 left
    dsimp only at ex
    rw [if_neg (show (1 : Word) ≠ 0#64 by decide)] at ex
    let m71 := proceed c.base 70 m70
    obtain ⟨h70,l71⟩ := l70.fall (j:=71) e rfl ex
    have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
    have add71 := Observed.RISCV64.execute_addi (prepared c.base 71 m71) _
      (.Regidx 0) (.Regidx 15) (24) (0) rfl (put15 _ _)
    let m72 := advanceRegister c.base 71 m71 .x15 (24)
    obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x15 (24) rfl (by decide) rfl add71
    have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
    have ptr72 : m72.regs.get? .x12 = some (a) := by
      simp (disch := decide) only [m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
    have src72 : m72.regs.get? .x15 = some (24) := advance_known _ _ _ _ _ (by decide)
    let m73 := stored c p 72 m72 a (24)
    obtain ⟨h72,l73⟩ := byteWrite e (j:=73) (v:=24) l72 out.head ptr72 (.Regidx 15)
      (reg15 _ _ ((prepare_read (by decide)).trans src72)) rfl rfl nz
    have r72 : Recorded c (event c.base 72 (some (a,1))) m72 m73 := by
      apply h72.recorded
      change event c.base 72 ((m72.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
      rw [ptr72];simp
    have v73 : m73.regs.get? .x12 = some (a) := by
      simp (disch := decide) only [m73,m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
    have add73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73) _
      (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v73)) (put12 _ _)
    let m74 := advanceRegister c.base 73 m73 .x12 (a+1)
    obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x12 (a+1) rfl (by decide) rfl add73
    have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
    have ptr74 : m74.regs.get? .x12 = some ((a+1)) := advance_known _ _ _ _ _ (by decide)
    have src74 : m74.regs.get? .x14 = some (1) := by
      simp (disch := decide) only [m74,m73,m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
    let m75 := stored c p 74 m74 (a+1) (1)
    obtain ⟨h74,l75⟩ := byteWrite e (j:=75) (v:=1) l74 out.rest.head ptr74 (.Regidx 14)
      (reg14 _ _ ((prepare_read (by decide)).trans src74)) rfl rfl nz
    have r74 : Recorded c (event c.base 74 (some ((a+1),1))) m74 m75 := by
      apply h74.recorded
      change event c.base 74 ((m74.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
      rw [ptr74];simp
    have v75 : m75.regs.get? .x12 = some (a+1) := by
      simp (disch := decide) only [m75,m74,m73,m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,xreg]
    have add75 := Observed.RISCV64.execute_addi (prepared c.base 75 m75) _
      (.Regidx 12) (.Regidx 12) (1) (a+1) (reg12 _ _ ((prepare_read (by decide)).trans v75)) (put12 _ _)
    let m76 := advanceRegister c.base 75 m75 .x12 (a+1+1)
    obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x12 (a+1+1) rfl (by decide) rfl add75
    have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
    have same : m76.mem = (writeByte p (writeByte p m a 24) (a+1) 1).mem :=
      byte_congr (a:=a+1) (p:=p) (v:=1) (byte_congr (a:=a) (p:=p) (v:=24) mem)
    rw [show a+word (0+1+1) = a+1+1 by rw [BitVec.add_assoc]; rfl]
    refine ⟨m76,r69 ( r70 ( r71 ( r72 ( r73 ( r74 ( r75 ( .done _))))))),⟨l76,?_, ?_, ?_, ?_, same⟩⟩
    all_goals simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m69,sp,arg,xreg,state]

theorem sendRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {a : Word} {m : Machine} (h : AtOption c p s t 76 a m)
    (d : Delta p c.payload (allocated c p s) m)
    (out : Offsets c.state c.q a (optionBytes 4 (sends c.q)).length) :
    ∃ u, Segment c.base c.caller t (sendCheck c ++ (if sends c.q then sendWrite c a else [])) u ∧
      AtOption c p s u 83 (a+word (optionBytes 4 (sends c.q)).length) (emit (writeByte p) a m (optionBytes 4 (sends c.q))) := by
  let m76 := t
  obtain ⟨l76,sp,arg,xreg,state,mem⟩ := h
  have rd76 : loadWord p m76 (c.input+72) = flag (sends c.q) :=
    readSends e z nz (d.same mem)
  rw [sendBytes] at out ⊢
  cases hv : sends c.q
  · rw [hv] at rd76 out
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,emit] at out rd76 ⊢
    have p76 : m76.regs.get? .x11 = some (c.input) := arg
    have ok76 : c.readable (c.input+72) 8 := ⟨rfl,(.inr (.inr (.inr (.inr rfl))))⟩
    let m77 := advanceRegister c.base 76 m76 .x14 (0)
    obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.input) (a:=c.input+72) (word:=0) e
      (.Regidx 11) (.Regidx 14) 72 .x14 id rfl ok76 (alignRead e ok76) rfl
      (reg11 _ _ ((prepare_read (by decide)).trans p76)) rd76 put14 rfl (by decide) rfl
    have r76 : Recorded c (event c.base 76 (some (c.input+72,8))) m76 m77 := by
      apply h76.recorded
      change event c.base 76 ((m76.regs.get? .x11).map (fun x => (x + (72#64),8))) = _
      rw [p76]; rfl
    have left : m77.regs.get? .x14 = some (0) := advance_known _ _ _ _ _ (by decide)
    have ex := branch77 e l77 left
    dsimp only at ex
    rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
    let m78 := redirect c.base 77 83 m77
    obtain ⟨h77,l78⟩ := l77.taken (j:=83) e ex
    have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨m78,r76 ( r77 ( .done _)),⟨l78,?_, ?_, ?_, ?_, mem⟩⟩
    all_goals simp (disch := decide) only [m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,sp,arg,xreg,state]
  · rw [hv] at rd76 out
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,emit] at out rd76 ⊢
    have p76 : m76.regs.get? .x11 = some (c.input) := arg
    have ok76 : c.readable (c.input+72) 8 := ⟨rfl,(.inr (.inr (.inr (.inr rfl))))⟩
    let m77 := advanceRegister c.base 76 m76 .x14 (1)
    obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.input) (a:=c.input+72) (word:=1) e
      (.Regidx 11) (.Regidx 14) 72 .x14 id rfl ok76 (alignRead e ok76) rfl
      (reg11 _ _ ((prepare_read (by decide)).trans p76)) rd76 put14 rfl (by decide) rfl
    have r76 : Recorded c (event c.base 76 (some (c.input+72,8))) m76 m77 := by
      apply h76.recorded
      change event c.base 76 ((m76.regs.get? .x11).map (fun x => (x + (72#64),8))) = _
      rw [p76]; rfl
    have left : m77.regs.get? .x14 = some (1) := advance_known _ _ _ _ _ (by decide)
    have ex := branch77 e l77 left
    dsimp only at ex
    rw [if_neg (show (1 : Word) ≠ 0#64 by decide)] at ex
    let m78 := proceed c.base 77 m77
    obtain ⟨h77,l78⟩ := l77.fall (j:=78) e rfl ex
    have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
    have add78 := Observed.RISCV64.execute_addi (prepared c.base 78 m78) _
      (.Regidx 0) (.Regidx 15) (32) (0) rfl (put15 _ _)
    let m79 := advanceRegister c.base 78 m78 .x15 (32)
    obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x15 (32) rfl (by decide) rfl add78
    have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
    have ptr79 : m79.regs.get? .x12 = some (a) := by
      simp (disch := decide) only [m79,m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,xreg]
    have src79 : m79.regs.get? .x15 = some (32) := advance_known _ _ _ _ _ (by decide)
    let m80 := stored c p 79 m79 a (32)
    obtain ⟨h79,l80⟩ := byteWrite e (j:=80) (v:=32) l79 out.head ptr79 (.Regidx 15)
      (reg15 _ _ ((prepare_read (by decide)).trans src79)) rfl rfl nz
    have r79 : Recorded c (event c.base 79 (some (a,1))) m79 m80 := by
      apply h79.recorded
      change event c.base 79 ((m79.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
      rw [ptr79];simp
    have v80 : m80.regs.get? .x12 = some (a) := by
      simp (disch := decide) only [m80,m79,m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,xreg]
    have add80 := Observed.RISCV64.execute_addi (prepared c.base 80 m80) _
      (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v80)) (put12 _ _)
    let m81 := advanceRegister c.base 80 m80 .x12 (a+1)
    obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x12 (a+1) rfl (by decide) rfl add80
    have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
    have ptr81 : m81.regs.get? .x12 = some ((a+1)) := advance_known _ _ _ _ _ (by decide)
    have src81 : m81.regs.get? .x14 = some (1) := by
      simp (disch := decide) only [m81,m80,m79,m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,xreg]
    let m82 := stored c p 81 m81 (a+1) (1)
    obtain ⟨h81,l82⟩ := byteWrite e (j:=82) (v:=1) l81 out.rest.head ptr81 (.Regidx 14)
      (reg14 _ _ ((prepare_read (by decide)).trans src81)) rfl rfl nz
    have r81 : Recorded c (event c.base 81 (some ((a+1),1))) m81 m82 := by
      apply h81.recorded
      change event c.base 81 ((m81.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
      rw [ptr81];simp
    have v82 : m82.regs.get? .x12 = some (a+1) := by
      simp (disch := decide) only [m82,m81,m80,m79,m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,xreg]
    have add82 := Observed.RISCV64.execute_addi (prepared c.base 82 m82) _
      (.Regidx 12) (.Regidx 12) (1) (a+1) (reg12 _ _ ((prepare_read (by decide)).trans v82)) (put12 _ _)
    let m83 := advanceRegister c.base 82 m82 .x12 (a+1+1)
    obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x12 (a+1+1) rfl (by decide) rfl add82
    have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
    have same : m83.mem = (writeByte p (writeByte p m a 32) (a+1) 1).mem :=
      byte_congr (a:=a+1) (p:=p) (v:=1) (byte_congr (a:=a) (p:=p) (v:=32) mem)
    rw [show a+word (0+1+1) = a+1+1 by rw [BitVec.add_assoc]; rfl]
    refine ⟨m83,r76 ( r77 ( r78 ( r79 ( r80 ( r81 ( r82 ( .done _))))))),⟨l83,?_, ?_, ?_, ?_, same⟩⟩
    all_goals simp (disch := decide) only [m83,m82,m81,m80,m79,m78,m77,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m76,sp,arg,xreg,state]


end Libp2p.GSSendSub.RISCV64
