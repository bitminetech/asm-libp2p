import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64PathConfigure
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


theorem stepSend (e : Boundary c p s) (nz : slot c.q ≠ 0) (l33 : Live c p s t 33) (mem : t.mem = (configured c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+slot c.q))
    (k14 : t.regs.get? .x14 = some (c.request)) :
    ∃ u, Segment c.base c.caller t (sendPath c) u ∧ Stable p s u ∧ greetArgs c p s u := by
  let m33 := t
  have ptr33 : m33.regs.get? .x14 = some (c.request) := by
    simp (disch := decide) only [m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ok33 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read33 : loadWord p m33 (c.request+8) = c.q.target := by
    have g := requestAt e (t:=m33) (ownedChange e (st.same rfl)) 8 (by decide)
    exact g.trans e.inputs.target
  let m34 := advanceRegister c.base 33 m33 .x15 (c.q.target)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.request) (a:=c.request+8) (word:=c.q.target) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok33 (alignRead e ok33) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put15 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.request+8,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr33]; rfl
  have ptr34 : m34.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have val34 : m34.regs.get? .x15 = some (c.q.target) := by
    simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  let m35 := storeAdvanced p c.base 34 m34 (c.state+slot c.q+352) (c.q.target)
  have ok34 : c.writable (c.state+slot c.q+352) := (slotWrite e nz 352 (by decide) (by decide))
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=c.q.target) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+352) e
    (.Regidx 15) (.Regidx 13) 352 rfl ok34 (alignWrite e ok34) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg15 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.state+slot c.q+352,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x13).map (fun y => (y + (352#64),8))) = _
    rw [ptr34]; rfl
  have st35 : Delta p c.rest (spills c p s) m35 := Delta.set e st (slotWrite e nz 352 (by decide) (by decide)) (fun _ h => .inr (.inl (slotPart e nz 352 (by decide) h))) (c.q.target)
  have ptr35 : m35.regs.get? .x14 = some (c.request) := by
    simp (disch := decide) only [m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ok35 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read35 : loadWord p m35 (c.request+16) = c.q.tag := by
    have g := requestAt e (t:=m35) (ownedChange e (st35.same rfl)) 16 (by decide)
    exact g.trans e.inputs.tag
  let m36 := advanceRegister c.base 35 m35 .x15 (c.q.tag)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.request) (a:=c.request+16) (word:=c.q.tag) e
    (.Regidx 14) (.Regidx 15) 16 .x15 id rfl ok35 (alignRead e ok35) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr35))
    read35 put15 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.request+16,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr35]; rfl
  have ptr36 : m36.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have val36 : m36.regs.get? .x15 = some (c.q.tag) := by
    simp (disch := decide) only [m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  let m37 := storeAdvanced p c.base 36 m36 (c.state+slot c.q+48) (c.q.tag)
  have ok36 : c.writable (c.state+slot c.q+48) := (slotWrite e nz 48 (by decide) (by decide))
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=c.q.tag) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+48) e
    (.Regidx 15) (.Regidx 13) 48 rfl ok36 (alignWrite e ok36) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg15 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.state+slot c.q+48,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x13).map (fun y => (y + (48#64),8))) = _
    rw [ptr36]; rfl
  have st37 : Delta p c.rest (spills c p s) m37 := Delta.set e st35 (slotWrite e nz 48 (by decide) (by decide)) (fun _ h => .inr (.inl (slotPart e nz 48 (by decide) h))) (c.q.tag)
  have ptr37 : m37.regs.get? .x14 = some (c.request) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ok37 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read37 : loadWord p m37 (c.request+24) = c.q.list := by
    have g := requestAt e (t:=m37) (ownedChange e (st37.same rfl)) 24 (by decide)
    exact g.trans e.inputs.proposals
  let m38 := advanceRegister c.base 37 m37 .x15 (c.q.list)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.request) (a:=c.request+24) (word:=c.q.list) e
    (.Regidx 14) (.Regidx 15) 24 .x15 id rfl ok37 (alignRead e ok37) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr37))
    read37 put15 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.request+24,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x14).map (fun y => (y + (24#64),8))) = _
    rw [ptr37]; rfl
  have ptr38 : m38.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have val38 : m38.regs.get? .x15 = some (c.q.list) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  let m39 := storeAdvanced p c.base 38 m38 (c.state+slot c.q+288) (c.q.list)
  have ok38 : c.writable (c.state+slot c.q+288) := (slotWrite e nz 288 (by decide) (by decide))
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=c.q.list) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+288) e
    (.Regidx 15) (.Regidx 13) 288 rfl ok38 (alignWrite e ok38) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg15 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.state+slot c.q+288,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x13).map (fun y => (y + (288#64),8))) = _
    rw [ptr38]; rfl
  have st39 : Delta p c.rest (spills c p s) m39 := Delta.set e st37 (slotWrite e nz 288 (by decide) (by decide)) (fun _ h => .inr (.inl (slotPart e nz 288 (by decide) h))) (c.q.list)
  have ptr39 : m39.regs.get? .x14 = some (c.request) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ok39 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (rfl)))))⟩
  have read39 : loadWord p m39 (c.request+32) = c.q.count := by
    have g := requestAt e (t:=m39) (ownedChange e (st39.same rfl)) 32 (by decide)
    exact g.trans e.inputs.count
  let m40 := advanceRegister c.base 39 m39 .x15 (c.q.count)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.request) (a:=c.request+32) (word:=c.q.count) e
    (.Regidx 14) (.Regidx 15) 32 .x15 id rfl ok39 (alignRead e ok39) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr39))
    read39 put15 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.request+32,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x14).map (fun y => (y + (32#64),8))) = _
    rw [ptr39]; rfl
  have ptr40 : m40.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have val40 : m40.regs.get? .x15 = some (c.q.count) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  let m41 := storeAdvanced p c.base 40 m40 (c.state+slot c.q+296) (c.q.count)
  have ok40 : c.writable (c.state+slot c.q+296) := (slotWrite e nz 296 (by decide) (by decide))
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (word:=c.q.count) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+296) e
    (.Regidx 15) (.Regidx 13) 296 rfl ok40 (alignWrite e ok40) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr40))
    (reg15 _ _ ((prepare_read (by decide)).trans val40)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.state+slot c.q+296,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x13).map (fun y => (y + (296#64),8))) = _
    rw [ptr40]; rfl
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 0) (.Regidx 15) 19 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 41 m41) = .ok 0#64 _ from rfl) (put15 _ _)
  let m42 := advanceRegister c.base 41 m41 .x15 (19#64)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x15 (19#64) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have ptr42 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have val42 : m42.regs.get? .x15 = some (19#64) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  let m43 := storeAdvanced p c.base 42 m42 (c.frame+56) (19#64)
  have ok42 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (word:=19#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok42 (alignWrite e ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr42))
    (reg15 _ _ ((prepare_read (by decide)).trans val42)) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+56,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr42]; rfl
  have src43 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src43)) (put11 _ _)
  let m44 := advanceRegister c.base 43 m43 .x11 (c.frame+48)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x11 (c.frame+48) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  let m45 := advanceRegister c.base 44 m44 .x12 (c.base-65360)
  have ex44 := literal (prepared c.base 44 m44) c.base ((prepare_read (by decide)).trans l44.pc)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x12 (c.base-65360) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have src45 : m45.regs.get? .x12 = some (c.base-65360) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 12) (.Regidx 12) 1656 _
    (reg12 _ _ ((prepare_read (by decide)).trans src45)) (put12 _ _)
  let m46 := advanceRegister c.base 45 m45 .x12 (c.base-65360+1656)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x12 (c.base-65360+1656) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  let m47 := enterGreet c.base m46
  obtain ⟨h46,stable⟩ := transferGreet e l46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  refine ⟨m47,r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (.done _)))))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq (storeEq (storeEq (storeEq mem (c.state+slot c.q+352) (c.q.target) p) (c.state+slot c.q+48) (c.q.tag) p) (c.state+slot c.q+288) (c.q.list) p) (c.state+slot c.q+296) (c.q.count) p) (c.frame+56) (19#64) p)⟩
  · exact read_put _ _ _
  · unfold m47 enterGreet
    rw [read_put_other _ _ _ _ (by decide),read_put,linkGreet]
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> first | rfl | congr 1 <;> bv_omega

end Libp2p.StreamOpen.RISCV64
