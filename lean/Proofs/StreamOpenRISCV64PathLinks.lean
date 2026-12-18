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


theorem stepLinks (e : Boundary c p s) (nz : slot c.q ≠ 0) (loc0 : Delta p c.localMem.Contains m t) (l76 : Live c p s t 76) (mem : t.mem = (staged2 c p m).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+slot c.q)) :
    ∃ u, Segment c.base c.caller t (linksPath c) u ∧ Live c p s u (if loadWord p m (c.state+slot c.q+112) = -1 then 97 else 92) ∧
      u.mem = (staged3 c p m).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112)) ∧ u.regs.get? .x17 = some (0#64) := by
  let m76 := t
  have ptr76 : m76.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ok76 : c.readable (c.state+slot c.q+24) 8 := ⟨rfl,.inl (slotWrite e nz 24 (by decide) (by decide))⟩
  have read76 : loadWord p m76 (c.state+slot c.q+24) = loadWord p m (c.state+slot c.q+24) := by
    have here : ∀ x, AtByte (c.state+slot c.q+24) 8 x → c.stateMem.Contains x := by
      intro x h
      exact slotPart e nz 24 (by decide) h
    have loc : Delta p c.localMem.Contains m m76 := loc0.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m77 := advanceRegister c.base 76 m76 .x15 (loadWord p m (c.state+slot c.q+24))
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+24) (word:=loadWord p m (c.state+slot c.q+24)) e
    (.Regidx 13) (.Regidx 15) 24 .x15 id rfl ok76 (alignRead e ok76) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr76))
    read76 put15 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.state+slot c.q+24,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x13).map (fun y => (y + (24#64),8))) = _
    rw [ptr76]; rfl
  have ptr77 : m77.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val77 : m77.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+24)) := by
    simp (disch := decide) only [m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m78 := storeAdvanced p c.base 77 m77 (c.frame+112) (loadWord p m (c.state+slot c.q+24))
  have before77 : m77.mem = (staged2 c p m).mem := mem
  have after77 : m78.mem = (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))).mem :=
    storeEq before77 (c.frame+112) (loadWord p m (c.state+slot c.q+24)) p
  have ok77 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))
  obtain ⟨h77,l78⟩ := l77.store (j:=78) (word:=loadWord p m (c.state+slot c.q+24)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 15) (.Regidx 2) 112 rfl ok77 (alignWrite e ok77) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr77))
    (reg15 _ _ ((prepare_read (by decide)).trans val77)) rfl
  have r77 : Recorded c (event c.base 77 (some (c.frame+112,8))) m77 m78 := by
    apply h77.recorded
    change event c.base 77 ((m77.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr77]; rfl
  have lc77 : Delta p c.localMem.Contains m m78 := Delta.set e (t:=m77) (loc0.same rfl) ok77 (fun _ h => framePart e (i:=112) (by decide) h) (loadWord p m (c.state+slot c.q+24))
  have ptr78 : m78.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ok78 : c.readable (c.state+slot c.q+96) 8 := ⟨rfl,.inl (slotWrite e nz 96 (by decide) (by decide))⟩
  have read78 : loadWord p m78 (c.state+slot c.q+96) = loadWord p m (c.state+slot c.q+96) := by
    have here : ∀ x, AtByte (c.state+slot c.q+96) 8 x → c.stateMem.Contains x := by
      intro x h
      exact slotPart e nz 96 (by decide) h
    have loc : Delta p c.localMem.Contains m m78 := lc77.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m79 := advanceRegister c.base 78 m78 .x15 (loadWord p m (c.state+slot c.q+96))
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+96) (word:=loadWord p m (c.state+slot c.q+96)) e
    (.Regidx 13) (.Regidx 15) 96 .x15 id rfl ok78 (alignRead e ok78) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr78))
    read78 put15 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.state+slot c.q+96,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x13).map (fun y => (y + (96#64),8))) = _
    rw [ptr78]; rfl
  have ptr79 : m79.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val79 : m79.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+96)) := by
    simp (disch := decide) only [m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m80 := storeAdvanced p c.base 79 m79 (c.frame+120) (loadWord p m (c.state+slot c.q+96))
  have before79 : m79.mem = (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))).mem := after77
  have after79 : m80.mem = (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))).mem :=
    storeEq before79 (c.frame+120) (loadWord p m (c.state+slot c.q+96)) p
  have ok79 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,rfl⟩ : c.writable (c.frame+120))
  obtain ⟨h79,l80⟩ := l79.store (j:=80) (word:=loadWord p m (c.state+slot c.q+96)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 15) (.Regidx 2) 120 rfl ok79 (alignWrite e ok79) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr79))
    (reg15 _ _ ((prepare_read (by decide)).trans val79)) rfl
  have r79 : Recorded c (event c.base 79 (some (c.frame+120,8))) m79 m80 := by
    apply h79.recorded
    change event c.base 79 ((m79.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr79]; rfl
  have lc79 : Delta p c.localMem.Contains m m80 := Delta.set e (t:=m79) (lc77.same rfl) ok79 (fun _ h => framePart e (i:=120) (by decide) h) (loadWord p m (c.state+slot c.q+96))
  have ptr80 : m80.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ok80 : c.readable (c.state+slot c.q+104) 8 := ⟨rfl,.inl (slotWrite e nz 104 (by decide) (by decide))⟩
  have read80 : loadWord p m80 (c.state+slot c.q+104) = loadWord p m (c.state+slot c.q+104) := by
    have here : ∀ x, AtByte (c.state+slot c.q+104) 8 x → c.stateMem.Contains x := by
      intro x h
      exact slotPart e nz 104 (by decide) h
    have loc : Delta p c.localMem.Contains m m80 := lc79.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m81 := advanceRegister c.base 80 m80 .x15 (loadWord p m (c.state+slot c.q+104))
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+104) (word:=loadWord p m (c.state+slot c.q+104)) e
    (.Regidx 13) (.Regidx 15) 104 .x15 id rfl ok80 (alignRead e ok80) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr80))
    read80 put15 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.state+slot c.q+104,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x13).map (fun y => (y + (104#64),8))) = _
    rw [ptr80]; rfl
  have ptr81 : m81.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val81 : m81.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+104)) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m82 := storeAdvanced p c.base 81 m81 (c.frame+128) (loadWord p m (c.state+slot c.q+104))
  have before81 : m81.mem = (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))).mem := after79
  have after81 : m82.mem = (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))).mem :=
    storeEq before81 (c.frame+128) (loadWord p m (c.state+slot c.q+104)) p
  have ok81 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,rfl⟩ : c.writable (c.frame+128))
  obtain ⟨h81,l82⟩ := l81.store (j:=82) (word:=loadWord p m (c.state+slot c.q+104)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 15) (.Regidx 2) 128 rfl ok81 (alignWrite e ok81) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr81))
    (reg15 _ _ ((prepare_read (by decide)).trans val81)) rfl
  have r81 : Recorded c (event c.base 81 (some (c.frame+128,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr81]; rfl
  have lc81 : Delta p c.localMem.Contains m m82 := Delta.set e (t:=m81) (lc79.same rfl) ok81 (fun _ h => framePart e (i:=128) (by decide) h) (loadWord p m (c.state+slot c.q+104))
  have ptr82 : m82.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ok82 : c.readable (c.state+slot c.q) 8 := ⟨rfl,.inl (show c.writable (c.state+slot c.q) from by simpa [word] using (slotWrite e nz 0 (by decide) (by decide)))⟩
  have read82 : loadWord p m82 (c.state+slot c.q) = loadWord p m (c.state+slot c.q) := by
    have here : ∀ x, AtByte (c.state+slot c.q) 8 x → c.stateMem.Contains x := by
      intro x h
      simpa [word] using (slotPart e nz 0 (by decide) (x:=x) (by simpa [word] using h))
    have loc : Delta p c.localMem.Contains m m82 := lc81.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m83 := advanceRegister c.base 82 m82 .x15 (loadWord p m (c.state+slot c.q))
  obtain ⟨h82,l83⟩ := l82.load (j:=83) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q) (word:=loadWord p m (c.state+slot c.q)) e
    (.Regidx 13) (.Regidx 15) 0 .x15 id rfl ok82 (alignRead e ok82) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr82))
    read82 put15 rfl (by decide) rfl
  have r82 : Recorded c (event c.base 82 (some (c.state+slot c.q,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr82]; simp
  have src83 : m83.regs.get? .x15 = some (loadWord p m (c.state+slot c.q)) := by
    simp (disch := decide) only [m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ex83 := Slot.RISCV64.execute_slli (prepared c.base 83 m83) _ (.Regidx 15) (.Regidx 15) (loadWord p m (c.state+slot c.q))
    (reg15 _ _ ((prepare_read (by decide)).trans src83)) (put15 _ _)
  let m84 := advanceRegister c.base 83 m83 .x15 ((loadWord p m (c.state+slot c.q)) <<< 32)
  obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x15 ((loadWord p m (c.state+slot c.q)) <<< 32) rfl (by decide) rfl ex83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have src84 : m84.regs.get? .x15 = some (loadWord p m (c.state+slot c.q) <<< 32) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ex84 := Slot.RISCV64.execute_srli (prepared c.base 84 m84) _ (.Regidx 15) (.Regidx 15) (loadWord p m (c.state+slot c.q) <<< 32)
    (reg15 _ _ ((prepare_read (by decide)).trans src84)) (put15 _ _)
  let m85 := advanceRegister c.base 84 m84 .x15 ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x15 ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32) rfl (by decide) rfl ex84
  have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
  have ptr85 : m85.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val85 : m85.regs.get? .x15 = some ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m86 := storeAdvanced p c.base 85 m85 (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  have before85 : m85.mem = (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))).mem := after81
  have after85 : m86.mem = (storeWord p (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))) (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)).mem :=
    storeEq before85 (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32) p
  have ok85 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,rfl⟩ : c.writable (c.frame+136))
  obtain ⟨h85,l86⟩ := l85.store (j:=86) (word:=(loadWord p m (c.state+slot c.q) <<< 32) >>> 32) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 15) (.Regidx 2) 136 rfl ok85 (alignWrite e ok85) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr85))
    (reg15 _ _ ((prepare_read (by decide)).trans val85)) rfl
  have r85 : Recorded c (event c.base 85 (some (c.frame+136,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr85]; rfl
  have lc85 : Delta p c.localMem.Contains m m86 := Delta.set e (t:=m85) (lc81.same rfl) ok85 (fun _ h => framePart e (i:=136) (by decide) h) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  have ptr86 : m86.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ok86 : c.readable (c.state+slot c.q+112) 8 := ⟨rfl,.inl (slotWrite e nz 112 (by decide) (by decide))⟩
  have read86 : loadWord p m86 (c.state+slot c.q+112) = loadWord p m (c.state+slot c.q+112) := by
    have here : ∀ x, AtByte (c.state+slot c.q+112) 8 x → c.stateMem.Contains x := by
      intro x h
      exact slotPart e nz 112 (by decide) h
    have loc : Delta p c.localMem.Contains m m86 := lc85.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m87 := advanceRegister c.base 86 m86 .x15 (loadWord p m (c.state+slot c.q+112))
  obtain ⟨h86,l87⟩ := l86.load (j:=87) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+112) (word:=loadWord p m (c.state+slot c.q+112)) e
    (.Regidx 13) (.Regidx 15) 112 .x15 id rfl ok86 (alignRead e ok86) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr86))
    read86 put15 rfl (by decide) rfl
  have r86 : Recorded c (event c.base 86 (some (c.state+slot c.q+112,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x13).map (fun y => (y + (112#64),8))) = _
    rw [ptr86]; rfl
  have ptr87 : m87.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val87 : m87.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112)) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m88 := storeAdvanced p c.base 87 m87 (c.frame+144) (loadWord p m (c.state+slot c.q+112))
  have before87 : m87.mem = (storeWord p (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))) (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)).mem := after85
  have after87 : m88.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))) (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)) (c.frame+144) (loadWord p m (c.state+slot c.q+112))).mem :=
    storeEq before87 (c.frame+144) (loadWord p m (c.state+slot c.q+112)) p
  have ok87 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,rfl⟩ : c.writable (c.frame+144))
  obtain ⟨h87,l88⟩ := l87.store (j:=88) (word:=loadWord p m (c.state+slot c.q+112)) (ptr:=c.frame) (a:=c.frame+144) e
    (.Regidx 15) (.Regidx 2) 144 rfl ok87 (alignWrite e ok87) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr87))
    (reg15 _ _ ((prepare_read (by decide)).trans val87)) rfl
  have r87 : Recorded c (event c.base 87 (some (c.frame+144,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x2).map (fun y => (y + (144#64),8))) = _
    rw [ptr87]; rfl
  have ex88 := Observed.RISCV64.execute_addi (prepared c.base 88 m88) _ (.Regidx 0) (.Regidx 16) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 88 m88) = .ok 0#64 _ from rfl) (put16 _ _)
  let m89 := advanceRegister c.base 88 m88 .x16 (-1#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x16 (-1#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have ptr89 : m89.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val89 : m89.regs.get? .x16 = some (-1) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m90 := storeAdvanced p c.base 89 m89 (c.frame+152) (-1)
  have before89 : m89.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))) (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)) (c.frame+144) (loadWord p m (c.state+slot c.q+112))).mem := after87
  have after89 : m90.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (staged2 c p m) (c.frame+112) (loadWord p m (c.state+slot c.q+24))) (c.frame+120) (loadWord p m (c.state+slot c.q+96))) (c.frame+128) (loadWord p m (c.state+slot c.q+104))) (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)) (c.frame+144) (loadWord p m (c.state+slot c.q+112))) (c.frame+152) (-1)).mem :=
    storeEq before89 (c.frame+152) (-1) p
  have ok89 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,rfl⟩ : c.writable (c.frame+152))
  obtain ⟨h89,l90⟩ := l89.store (j:=90) (word:=-1) (ptr:=c.frame) (a:=c.frame+152) e
    (.Regidx 16) (.Regidx 2) 152 rfl ok89 (alignWrite e ok89) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr89))
    (reg16 _ _ ((prepare_read (by decide)).trans val89)) rfl
  have r89 : Recorded c (event c.base 89 (some (c.frame+152,8))) m89 m90 := by
    apply h89.recorded
    change event c.base 89 ((m89.regs.get? .x2).map (fun y => (y + (152#64),8))) = _
    rw [ptr89]; rfl
  have ex90 := Observed.RISCV64.execute_addi (prepared c.base 90 m90) _ (.Regidx 0) (.Regidx 17) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 90 m90) = .ok 0#64 _ from rfl) (put17 _ _)
  let m91 := advanceRegister c.base 90 m90 .x17 (0#64)
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x17 (0#64) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have bl : m91.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112)) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have br : m91.regs.get? .x16 = some (-1) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m92 := go c.base 91 97 m91 (loadWord p m (c.state+slot c.q+112) = -1)
  obtain ⟨h91,l92⟩ := l91.choose (j:=97) (k:=92) e rfl (loadWord p m (c.state+slot c.q+112) = -1) (branch91 e l91 bl br)
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  refine ⟨m92,r76 (r77 (r78 (r79 (r80 (r81 (r82 (r83 (r84 (r85 (r86 (r87 (r88 (r89 (r90 (r91 (.done _)))))))))))))))),l92,(go_mem _ _ _ _ _).trans after89,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
