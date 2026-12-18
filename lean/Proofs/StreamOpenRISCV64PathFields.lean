import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Pack
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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



open SeenFind (AtByte)

variable {m n : Machine}


theorem stepFields (e : Boundary c p s) (loc0 : Delta p c.localMem.Contains m t) (l67 : Live c p s t 67) (mem : t.mem = (staged1 c p m).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+slot c.q))
    (k14 : t.regs.get? .x14 = some (conn c.q)) :
    ∃ u, Segment c.base c.caller t (fieldsPath c) u ∧ Live c p s u 76 ∧
      u.mem = (staged2 c p m).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+slot c.q) := by
  let m67 := t
  have lhs67 : m67.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have rhs67 : m67.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ex67 := Observed.RISCV64.execute_add (prepared c.base 67 m67) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs67)) (reg10 _ _ ((prepare_read (by decide)).trans rhs67)) (put14 _ _)
  rw [show (conn c.q) + (c.state) = c.state+conn c.q from BitVec.add_comm _ _] at ex67
  let m68 := advanceRegister c.base 67 m67 .x14 (c.state+conn c.q)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x14 (c.state+conn c.q) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have ptr68 : m68.regs.get? .x14 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ok68 : c.readable (c.state+conn c.q+1520) 8 := ⟨rfl,.inl (connWrite e 1520 (by decide) (by decide))⟩
  have read68 : loadWord p m68 (c.state+conn c.q+1520) = loadWord p m (c.state+conn c.q+1520) := by
    have here : ∀ x, AtByte (c.state+conn c.q+1520) 8 x → c.stateMem.Contains x := by
      intro x h
      exact connPart e 1520 (by decide) h
    have loc : Delta p c.localMem.Contains m m68 := loc0.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m69 := advanceRegister c.base 68 m68 .x15 (loadWord p m (c.state+conn c.q+1520))
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1520) (word:=loadWord p m (c.state+conn c.q+1520)) e
    (.Regidx 14) (.Regidx 15) 1520 .x15 id rfl ok68 (alignRead e ok68) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr68))
    read68 put15 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.state+conn c.q+1520,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x14).map (fun y => (y + (1520#64),8))) = _
    rw [ptr68]; rfl
  have ptr69 : m69.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have val69 : m69.regs.get? .x15 = some (loadWord p m (c.state+conn c.q+1520)) := by
    simp (disch := decide) only [m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  let m70 := storeAdvanced p c.base 69 m69 (c.frame+72) (loadWord p m (c.state+conn c.q+1520))
  have before69 : m69.mem = (staged1 c p m).mem := mem
  have after69 : m70.mem = (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))).mem :=
    storeEq before69 (c.frame+72) (loadWord p m (c.state+conn c.q+1520)) p
  have ok69 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h69,l70⟩ := l69.store (j:=70) (word:=loadWord p m (c.state+conn c.q+1520)) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok69 (alignWrite e ok69) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr69))
    (reg15 _ _ ((prepare_read (by decide)).trans val69)) rfl
  have r69 : Recorded c (event c.base 69 (some (c.frame+72,8))) m69 m70 := by
    apply h69.recorded
    change event c.base 69 ((m69.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr69]; rfl
  have lc69 : Delta p c.localMem.Contains m m70 := Delta.set e (t:=m69) (loc0.same rfl) ok69 (fun _ h => framePart e (i:=72) (by decide) h) (loadWord p m (c.state+conn c.q+1520))
  have ptr70 : m70.regs.get? .x14 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ok70 : c.readable (c.state+conn c.q+1528) 8 := ⟨rfl,.inl (connWrite e 1528 (by decide) (by decide))⟩
  have read70 : loadWord p m70 (c.state+conn c.q+1528) = loadWord p m (c.state+conn c.q+1528) := by
    have here : ∀ x, AtByte (c.state+conn c.q+1528) 8 x → c.stateMem.Contains x := by
      intro x h
      exact connPart e 1528 (by decide) h
    have loc : Delta p c.localMem.Contains m m70 := lc69.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m71 := advanceRegister c.base 70 m70 .x15 (loadWord p m (c.state+conn c.q+1528))
  obtain ⟨h70,l71⟩ := l70.load (j:=71) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1528) (word:=loadWord p m (c.state+conn c.q+1528)) e
    (.Regidx 14) (.Regidx 15) 1528 .x15 id rfl ok70 (alignRead e ok70) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr70))
    read70 put15 rfl (by decide) rfl
  have r70 : Recorded c (event c.base 70 (some (c.state+conn c.q+1528,8))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x14).map (fun y => (y + (1528#64),8))) = _
    rw [ptr70]; rfl
  have ptr71 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have val71 : m71.regs.get? .x15 = some (loadWord p m (c.state+conn c.q+1528)) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  let m72 := storeAdvanced p c.base 71 m71 (c.frame+160) (loadWord p m (c.state+conn c.q+1528))
  have before71 : m71.mem = (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))).mem := after69
  have after71 : m72.mem = (storeWord p (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))) (c.frame+160) (loadWord p m (c.state+conn c.q+1528))).mem :=
    storeEq before71 (c.frame+160) (loadWord p m (c.state+conn c.q+1528)) p
  have ok71 : c.writable (c.frame+160) := (.inl ⟨160,by decide,by decide,rfl⟩ : c.writable (c.frame+160))
  obtain ⟨h71,l72⟩ := l71.store (j:=72) (word:=loadWord p m (c.state+conn c.q+1528)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 15) (.Regidx 2) 160 rfl ok71 (alignWrite e ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr71))
    (reg15 _ _ ((prepare_read (by decide)).trans val71)) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+160,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr71]; rfl
  have lc71 : Delta p c.localMem.Contains m m72 := Delta.set e (t:=m71) (lc69.same rfl) ok71 (fun _ h => framePart e (i:=160) (by decide) h) (loadWord p m (c.state+conn c.q+1528))
  have ptr72 : m72.regs.get? .x14 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ok72 : c.readable (c.state+conn c.q+1544) 8 := ⟨rfl,.inl (connWrite e 1544 (by decide) (by decide))⟩
  have read72 : loadWord p m72 (c.state+conn c.q+1544) = loadWord p m (c.state+conn c.q+1544) := by
    have here : ∀ x, AtByte (c.state+conn c.q+1544) 8 x → c.stateMem.Contains x := by
      intro x h
      exact connPart e 1544 (by decide) h
    have loc : Delta p c.localMem.Contains m m72 := lc71.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m73 := advanceRegister c.base 72 m72 .x15 (loadWord p m (c.state+conn c.q+1544))
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1544) (word:=loadWord p m (c.state+conn c.q+1544)) e
    (.Regidx 14) (.Regidx 15) 1544 .x15 id rfl ok72 (alignRead e ok72) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr72))
    read72 put15 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.state+conn c.q+1544,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x14).map (fun y => (y + (1544#64),8))) = _
    rw [ptr72]; rfl
  have ptr73 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have val73 : m73.regs.get? .x15 = some (loadWord p m (c.state+conn c.q+1544)) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  let m74 := storeAdvanced p c.base 73 m73 (c.frame+168) (loadWord p m (c.state+conn c.q+1544))
  have before73 : m73.mem = (storeWord p (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))) (c.frame+160) (loadWord p m (c.state+conn c.q+1528))).mem := after71
  have after73 : m74.mem = (storeWord p (storeWord p (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))) (c.frame+160) (loadWord p m (c.state+conn c.q+1528))) (c.frame+168) (loadWord p m (c.state+conn c.q+1544))).mem :=
    storeEq before73 (c.frame+168) (loadWord p m (c.state+conn c.q+1544)) p
  have ok73 : c.writable (c.frame+168) := (.inl ⟨168,by decide,by decide,rfl⟩ : c.writable (c.frame+168))
  obtain ⟨h73,l74⟩ := l73.store (j:=74) (word:=loadWord p m (c.state+conn c.q+1544)) (ptr:=c.frame) (a:=c.frame+168) e
    (.Regidx 15) (.Regidx 2) 168 rfl ok73 (alignWrite e ok73) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr73))
    (reg15 _ _ ((prepare_read (by decide)).trans val73)) rfl
  have r73 : Recorded c (event c.base 73 (some (c.frame+168,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x2).map (fun y => (y + (168#64),8))) = _
    rw [ptr73]; rfl
  have lc73 : Delta p c.localMem.Contains m m74 := Delta.set e (t:=m73) (lc71.same rfl) ok73 (fun _ h => framePart e (i:=168) (by decide) h) (loadWord p m (c.state+conn c.q+1544))
  have ptr74 : m74.regs.get? .x14 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ok74 : c.readable (c.state+conn c.q+1464) 8 := ⟨rfl,.inl (connWrite e 1464 (by decide) (by decide))⟩
  have read74 : loadWord p m74 (c.state+conn c.q+1464) = loadWord p m (c.state+conn c.q+1464) := by
    have here : ∀ x, AtByte (c.state+conn c.q+1464) 8 x → c.stateMem.Contains x := by
      intro x h
      exact connPart e 1464 (by decide) h
    have loc : Delta p c.localMem.Contains m m74 := lc73.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m75 := advanceRegister c.base 74 m74 .x15 (loadWord p m (c.state+conn c.q+1464))
  obtain ⟨h74,l75⟩ := l74.load (j:=75) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1464) (word:=loadWord p m (c.state+conn c.q+1464)) e
    (.Regidx 14) (.Regidx 15) 1464 .x15 id rfl ok74 (alignRead e ok74) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr74))
    read74 put15 rfl (by decide) rfl
  have r74 : Recorded c (event c.base 74 (some (c.state+conn c.q+1464,8))) m74 m75 := by
    apply h74.recorded
    change event c.base 74 ((m74.regs.get? .x14).map (fun y => (y + (1464#64),8))) = _
    rw [ptr74]; rfl
  have ptr75 : m75.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have val75 : m75.regs.get? .x15 = some (loadWord p m (c.state+conn c.q+1464)) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  let m76 := storeAdvanced p c.base 75 m75 (c.frame+176) (loadWord p m (c.state+conn c.q+1464))
  have before75 : m75.mem = (storeWord p (storeWord p (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))) (c.frame+160) (loadWord p m (c.state+conn c.q+1528))) (c.frame+168) (loadWord p m (c.state+conn c.q+1544))).mem := after73
  have after75 : m76.mem = (storeWord p (storeWord p (storeWord p (storeWord p (staged1 c p m) (c.frame+72) (loadWord p m (c.state+conn c.q+1520))) (c.frame+160) (loadWord p m (c.state+conn c.q+1528))) (c.frame+168) (loadWord p m (c.state+conn c.q+1544))) (c.frame+176) (loadWord p m (c.state+conn c.q+1464))).mem :=
    storeEq before75 (c.frame+176) (loadWord p m (c.state+conn c.q+1464)) p
  have ok75 : c.writable (c.frame+176) := (.inl ⟨176,by decide,by decide,rfl⟩ : c.writable (c.frame+176))
  obtain ⟨h75,l76⟩ := l75.store (j:=76) (word:=loadWord p m (c.state+conn c.q+1464)) (ptr:=c.frame) (a:=c.frame+176) e
    (.Regidx 15) (.Regidx 2) 176 rfl ok75 (alignWrite e ok75) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr75))
    (reg15 _ _ ((prepare_read (by decide)).trans val75)) rfl
  have r75 : Recorded c (event c.base 75 (some (c.frame+176,8))) m75 m76 := by
    apply h75.recorded
    change event c.base 75 ((m75.regs.get? .x2).map (fun y => (y + (176#64),8))) = _
    rw [ptr75]; rfl
  refine ⟨m76,r67 (r68 (r69 (r70 (r71 (r72 (r73 (r74 (r75 (.done _))))))))),l76,after75,?_,?_,?_⟩
  · simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
