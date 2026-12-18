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


theorem stepCleanup (e : Boundary c p s) (nz : slot c.q ≠ 0) (loc0 : Delta p c.localMem.Contains m t) (key : loadWord p t (c.frame+48) = slot c.q) (l54 : Live c p s t 54) (mem : t.mem = m.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (cleanupPath c) u ∧ Live c p s u 67 ∧
      u.mem = (staged1 c p m).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+slot c.q) ∧ u.regs.get? .x14 = some (conn c.q) := by
  let m54 := t
  have ptr54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok54 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read54 : loadWord p m54 (c.frame+16) = c.state := by
    exact keep16 e (st.same rfl)
  let m55 := advanceRegister c.base 54 m54 .x10 (c.state)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok54 (alignRead e ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr54))
    read54 put10 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+16,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr54]; rfl
  have ptr55 : m55.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok55 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read55 : loadWord p m55 (c.frame+48) = slot c.q := by
    exact key
  let m56 := advanceRegister c.base 55 m55 .x13 (slot c.q)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.frame) (a:=c.frame+48) (word:=slot c.q) e
    (.Regidx 2) (.Regidx 13) 48 .x13 id rfl ok55 (alignRead e ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put13 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+48,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr55]; rfl
  have lhs56 : m56.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have rhs56 : m56.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ex56 := Observed.RISCV64.execute_add (prepared c.base 56 m56) _ (.Regidx 10) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs56)) (reg10 _ _ ((prepare_read (by decide)).trans rhs56)) (put13 _ _)
  rw [show (slot c.q) + (c.state) = c.state+slot c.q from BitVec.add_comm _ _] at ex56
  let m57 := advanceRegister c.base 56 m56 .x13 (c.state+slot c.q)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x13 (c.state+slot c.q) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have ptr57 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok57 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read57 : loadWord p m57 (c.frame+24) = c.request := by
    exact keep24 e (st.same rfl)
  let m58 := advanceRegister c.base 57 m57 .x14 (c.request)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 14) 24 .x14 id rfl ok57 (alignRead e ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr57))
    read57 put14 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+24,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr57]; rfl
  have ptr58 : m58.regs.get? .x14 = some (c.request) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok58 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read58 : loadWord p m58 (c.request) = conn c.q := by
    have g := requestAt e (t:=m58) (ownedChange e (st.same rfl)) 0 (by decide)
    simp [word] at g
    exact g.trans e.inputs.connection
  let m59 := advanceRegister c.base 58 m58 .x14 (conn c.q)
  obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 14) (.Regidx 14) 0 .x14 id rfl ok58 (alignRead e ok58) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr58))
    read58 put14 rfl (by decide) rfl
  have r58 : Recorded c (event c.base 58 (some (c.request,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr58]; simp
  have ptr59 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have val59 : m59.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m60 := storeAdvanced p c.base 59 m59 (c.frame+80) (conn c.q)
  have ok59 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h59,l60⟩ := l59.store (j:=60) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 14) (.Regidx 2) 80 rfl ok59 (alignWrite e ok59) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr59))
    (reg14 _ _ ((prepare_read (by decide)).trans val59)) rfl
  have r59 : Recorded c (event c.base 59 (some (c.frame+80,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr59]; rfl
  have lc59 : Delta p c.localMem.Contains m m60 := Delta.set e loc0 ok59 (fun _ h => framePart e (i:=80) (by decide) h) (conn c.q)
  have ex60 := Observed.RISCV64.execute_addi (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 60 m60) = .ok 0#64 _ from rfl) (put15 _ _)
  let m61 := advanceRegister c.base 60 m60 .x15 (0#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x15 (0#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have ptr61 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have val61 : m61.regs.get? .x15 = some (0) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m62 := storeAdvanced p c.base 61 m61 (c.frame+56) (0)
  have ok61 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=0) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok61 (alignWrite e ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg15 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+56,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr61]; rfl
  have lc61 : Delta p c.localMem.Contains m m62 := Delta.set e lc59 ok61 (fun _ h => framePart e (i:=56) (by decide) h) (0)
  have ptr62 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have val62 : m62.regs.get? .x15 = some (0) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m63 := storeAdvanced p c.base 62 m62 (c.frame+104) (0)
  have ok62 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (word:=0) (ptr:=c.frame) (a:=c.frame+104) e
    (.Regidx 15) (.Regidx 2) 104 rfl ok62 (alignWrite e ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr62))
    (reg15 _ _ ((prepare_read (by decide)).trans val62)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+104,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map (fun y => (y + (104#64),8))) = _
    rw [ptr62]; rfl
  have lc62 : Delta p c.localMem.Contains m m63 := Delta.set e lc61 ok62 (fun _ h => framePart e (i:=104) (by decide) h) (0)
  have ptr63 : m63.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok63 : c.readable (c.state+slot c.q+288) 8 := ⟨rfl,.inl (slotWrite e nz 288 (by decide) (by decide))⟩
  have read63 : loadWord p m63 (c.state+slot c.q+288) = loadWord p m (c.state+slot c.q+288) := by
    have here : ∀ x, AtByte (c.state+slot c.q+288) 8 x → c.stateMem.Contains x := by
      intro x h
      exact slotPart e nz 288 (by decide) h
    have loc : Delta p c.localMem.Contains m m63 := lc62.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m64 := advanceRegister c.base 63 m63 .x15 (loadWord p m (c.state+slot c.q+288))
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+288) (word:=loadWord p m (c.state+slot c.q+288)) e
    (.Regidx 13) (.Regidx 15) 288 .x15 id rfl ok63 (alignRead e ok63) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr63))
    read63 put15 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.state+slot c.q+288,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x13).map (fun y => (y + (288#64),8))) = _
    rw [ptr63]; rfl
  have ptr64 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have val64 : m64.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+288)) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m65 := storeAdvanced p c.base 64 m64 (c.frame+64) (loadWord p m (c.state+slot c.q+288))
  have ok64 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h64,l65⟩ := l64.store (j:=65) (word:=loadWord p m (c.state+slot c.q+288)) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok64 (alignWrite e ok64) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr64))
    (reg15 _ _ ((prepare_read (by decide)).trans val64)) rfl
  have r64 : Recorded c (event c.base 64 (some (c.frame+64,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr64]; rfl
  have src65 : m65.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ex65 := Observed.RISCV64.execute_addi (prepared c.base 65 m65) _ (.Regidx 14) (.Regidx 15) 1520 _
    (reg14 _ _ ((prepare_read (by decide)).trans src65)) (put15 _ _)
  let m66 := advanceRegister c.base 65 m65 .x15 (conn c.q+1520)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x15 (conn c.q+1520) rfl (by decide) rfl ex65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have ptr66 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have val66 : m66.regs.get? .x15 = some (conn c.q+1520) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m67 := storeAdvanced p c.base 66 m66 (c.frame+88) (conn c.q+1520)
  have ok66 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))
  obtain ⟨h66,l67⟩ := l66.store (j:=67) (word:=conn c.q+1520) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 15) (.Regidx 2) 88 rfl ok66 (alignWrite e ok66) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr66))
    (reg15 _ _ ((prepare_read (by decide)).trans val66)) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame+88,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr66]; rfl
  refine ⟨m67,r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (r66 (.done _))))))))))))),l67,(storeEq (storeEq (storeEq (storeEq (storeEq mem (c.frame+80) (conn c.q) p) (c.frame+56) (0) p) (c.frame+104) (0) p) (c.frame+64) (loadWord p m (c.state+slot c.q+288)) p) (c.frame+88) (conn c.q+1520) p),?_,?_,?_,?_⟩
  · simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
