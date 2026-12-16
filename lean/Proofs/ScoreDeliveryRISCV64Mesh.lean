import Proofs.ScoreDeliveryRISCV64Count
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem member (e : Boundary c p s) (h : StateAt c p s t 68 m f mask) :
    ∃ u, Segment c.base c.caller t (testMesh c) u ∧
      StateAt c p s u (if mask = 0#64 then 76 else 70) m f mask := by
  obtain ⟨l68,sp,mem,ctl,slots⟩ := h
  let m68 := t
  have ptr68 : m68.regs.get? .x2 = some (c.frame) := by
    exact sp
  have ok68 : c.readable (c.frame+24) 8 := (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
  have value68 : loadWord p m68 (c.frame+24) = mask := by
    exact slots.2.2.2.1
  let m69 := advanceRegister c.base 68 m68 .x13 (mask)
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (word:=mask) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok68 (alignRead e ok68) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr68)) value68 put13 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.frame+24,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [ptr68]; rfl
  have test69 : m69.regs.get? .x13 = some (mask) := by
    simp (disch := decide) only [m69,m68,go_other,advance_other,advance_known,store_other,proceeded,redirected]
  let m70 := go c.base 69 76 m69 (mask = 0#64)
  obtain ⟨h69,l70⟩ := l69.choose (j:=76) (k:=70) e rfl (mask = 0#64) (branch69 e l69 test69)
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl

  have eq : m70.mem = t.mem := go_mem _ _ _ _ _
  refine ⟨m70,r68 (r69 (.done _)),l70,?_,mem.same eq,?_,slots.same eq⟩
  all_goals simp (disch := decide) only [controls,m70,m69,m68,go_other,advance_other,sp] <;> exact ctl

theorem prepareMesh (e : Boundary c p s) (h : StateAt c p s t 70 m f mask) :
    ∃ u, Segment c.base c.caller t (meshPrep c) u ∧
      StateAt c p s u 38 m f 0 ∧ u.regs.get? .x10 = some c.meshPtr ∧ u.regs.get? .x13 = some c.q.meshCap := by
  obtain ⟨l70,sp,mem,ctl,slots⟩ := h
  let m70 := t
  have cleared := Slots.clear e slots
  have ptr70 : m70.regs.get? .x2 = some (c.frame) := by
    exact sp
  have ok70 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m71 := storeAdvanced p c.base 70 m70 (c.frame+24) (0#64)
  obtain ⟨h70,l71⟩ := l70.store (j:=71) (word:=0#64) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 0) (.Regidx 2) 24 rfl ok70 (alignWrite e ok70) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr70)) rfl rfl
  have r70 : Recorded c (event c.base 70 (some (c.frame+24,8))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [ptr70]; rfl
  have ptr71 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  have ok71 : c.readable (c.frame+8) 8 := (canRead (.inl (.inr (.inl rfl))))
  have value71 : loadWord p m71 (c.frame+8) = cell c.state c.q := by
    exact cleared.2.1
  let m72 := advanceRegister c.base 71 m71 .x10 (cell c.state c.q)
  obtain ⟨h71,l72⟩ := l71.load (j:=72) (word:=cell c.state c.q) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok71 (alignRead e ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr71)) value71 put10 rfl (by decide) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+8,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [ptr71]; rfl
  have ptr72 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,m70,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  have ok72 : c.readable (c.frame+16) 8 := (canRead (.inl (.inr (.inr (.inl rfl)))))
  have value72 : loadWord p m72 (c.frame+16) = topicSlot c.state c.q := by
    exact cleared.2.2.1
  let m73 := advanceRegister c.base 72 m72 .x16 (topicSlot c.state c.q)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (word:=topicSlot c.state c.q) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 2) (.Regidx 16) 16 .x16 id rfl ok72 (alignRead e ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr72)) value72 put16 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+16,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [ptr72]; rfl
  have src73 : m73.regs.get? .x10 = some (cell c.state c.q) := by
    simp (disch := decide) only [m73,m72,m71,m70,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  let m74 := advanceRegister c.base 73 m73 .x10 (c.meshPtr)
  have ex73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73)
    _ (.Regidx 10) (.Regidx 10) (32) (cell c.state c.q)
    (reg10 _ _ ((prepare_read (by decide)).trans src73)) (put10 _ _)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x10 (c.meshPtr) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have ptr74 : m74.regs.get? .x16 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  have ok74 : c.readable (topicSlot c.state c.q+400) 8 := ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩
  have value74 : loadWord p m74 (topicSlot c.state c.q+400) = c.q.meshCap := by
    exact cleared.2.2.2.2.2.2
  let m75 := advanceRegister c.base 74 m74 .x13 (c.q.meshCap)
  obtain ⟨h74,l75⟩ := l74.load (j:=75) (word:=c.q.meshCap) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+400) e
    (.Regidx 16) (.Regidx 13) 400 .x13 id rfl ok74 (alignRead e ok74) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr74)) value74 put13 rfl (by decide) rfl
  have r74 : Recorded c (event c.base 74 (some (topicSlot c.state c.q+400,8))) m74 m75 := by
    apply h74.recorded
    change event c.base 74 ((m74.regs.get? .x16).map (fun x => (x + 400#64,8))) = _
    rw [ptr74]; rfl
  let m76 := redirect c.base 75 38 m75
  obtain ⟨h75,l76⟩ := jump75 e l75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have eq : m76.mem = (storeWord p t (c.frame+24) 0).mem := rfl
  refine ⟨m76,r70 (r71 (r72 (r73 (r74 (r75 (.done _)))))),⟨l76,?_,(Frame.word e mem (.inr (.inr (.inr (.inl rfl)))) _).same eq,?_,cleared.same eq⟩,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m76,m75,m74,m73,m72,m71,m70,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp] <;> exact ctl

theorem mesh (e : Boundary c p s)
    (h : StateAt c p s t (if maskOf c = 0#64 then 76 else 70) (firstResult c p s) (firstFlags c s) (maskOf c)) :
    ∃ ys u, meshRun c p t ys u ∧ TraceOf c p c.meshPtr c.q.meshCount (inMesh c.q) ys ∧
      StateAt c p s u 76 (meshStep .riscv64 (storeWord p) c.state c.q (firstResult c p s))
        (if inMesh c.q then stepFlags (firstFlags c s) c.q.meshCount c.q.meshCap else firstFlags c s) 0 := by
  unfold meshRun meshStep TraceOf
  by_cases inside : inMesh c.q
  case neg =>
    have z : maskOf c = 0#64 := Classical.byContradiction inside
    rw [if_pos z,z] at h
    simp only [if_neg inside]
    exact ⟨[],t,⟨rfl,rfl⟩,rfl,h⟩
  have nz : maskOf c ≠ 0#64 := inside
  rw [if_neg nz] at h
  obtain ⟨v,g,st,ptr,cap⟩ := prepareMesh e h
  obtain ⟨ys,u,run,trace,next⟩ := counted e (.inr rfl) st ptr cap (meshCount e)
  obtain ⟨w,r,done⟩ := member e next
  rw [if_pos (by rfl : (0 : Word) = 0#64)] at done
  simp only [if_pos inside]
  exact ⟨ys,w,⟨v,u,g,run,r⟩,trace,done⟩

end Libp2p.ScoreDelivery.RISCV64
