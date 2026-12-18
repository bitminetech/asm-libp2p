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

theorem step_writeCallNo (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) (choice : ¬(h.length-h.sent < g.room c.q-16)) :
    Progress c p s ⟨.writeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have mid : ∃ v, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]) v ∧
      Frame c p s v ∧ v.mem = t.mem ∧ Live c p s v 86 ∧ v.regs.get? .x2 = some c.frame ∧
      registers c v (Edge.dst c.q ⟨.writeCall h xs,g⟩) := by as_aux_lemma =>
    have l53 : Live c p s t 53 := f.live e pc
    change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
    let m53 := t
    have queue : g.queue = h::xs := ok.1
    have cond : ¬g.room c.q < 17 := ok.2
    have valid : Ready c.q g := e.valid _ _ path
    have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
    obtain ⟨headEq,headNe,_,_⟩ := headFacts valid queue
    have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
      simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
    have gapSub : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g + 18446744073709551600#64 =
        g.room c.q - 16 := by rw [gap,BitVec.sub_eq_add_neg]; rfl
    have fits := (headFacts valid queue).2.2
    have ptr53 : m53.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
      simp (disch := decide) only [m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ok53 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
    have read53 : loadWord p m53 ((c.buffers.stream c.q)+88) = g.head := by
      rw [sameRead p (show m53.mem = t.mem from rfl)]
      exact md.head
    let m54 := advanceRegister c.base 53 m53 .x5 (g.head)
    obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
      (.Regidx 18) (.Regidx 5) 88 .x5 id rfl ok53 (alignRead e ok53) rfl
      (reg18 _ _ ((prepare_read (by decide)).trans ptr53))
      read53 put5 rfl (by decide) rfl
    have r53 : Recorded c (event c.base 53 (some ((c.buffers.stream c.q)+88,8))) m53 m54 := by
      apply h53.recorded
      change event c.base 53 ((m53.regs.get? .x18).map (fun y => (y + (88#64),8))) = _
      rw [ptr53]; rfl
    have ex54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _ (.Regidx 0) (.Regidx 6) 4095 _
      (show (rX_bits (.Regidx 0)).run (prepared c.base 54 m54) = .ok 0#64 _ from rfl) (put6 _ _)
    let m55 := advanceRegister c.base 54 m54 .x6 (18446744073709551615#64)
    obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex54
    have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
    have lhs55 : m55.regs.get? .x5 = some ((g.head)) := by
      simp (disch := decide) only [m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs55 : m55.regs.get? .x6 = some ((18446744073709551615#64)) := by
      simp (disch := decide) only [m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have br55 := branch55 e l55 lhs55 rhs55
    dsimp only at br55
    have test55 : ¬((g.head) = (18446744073709551615#64)) := by rw [headEq]; exact headNe
    erw [if_neg test55] at br55
    let m56 := proceed c.base 55 m55
    obtain ⟨h55,l56⟩ := l55.fall (j:=56) e rfl br55
    have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
    have lhs56 : m56.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
      simp (disch := decide) only [m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs56 : m56.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
      simp (disch := decide) only [m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex56 := Observed.RISCV64.execute_sub (prepared c.base 56 m56) _ (.Regidx 19) (.Regidx 20) (.Regidx 7) _ _
      (reg20 _ _ ((prepare_read (by decide)).trans lhs56)) (reg19 _ _ ((prepare_read (by decide)).trans rhs56)) (put7 _ _)
    let m57 := advanceRegister c.base 56 m56 .x7 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
    obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x7 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex56
    have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
    have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 0) (.Regidx 6) 17 _
      (show (rX_bits (.Regidx 0)).run (prepared c.base 57 m57) = .ok 0#64 _ from rfl) (put6 _ _)
    let m58 := advanceRegister c.base 57 m57 .x6 (17#64)
    obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x6 (17#64) rfl (by decide) rfl ex57
    have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
    have lhs58 : m58.regs.get? .x7 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
      simp (disch := decide) only [m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs58 : m58.regs.get? .x6 = some ((17#64)) := by
      simp (disch := decide) only [m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have br58 := branch58 e l58 lhs58 rhs58
    dsimp only at br58
    have test58 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((17#64)).toNat) := by rw [gap]; exact cond
    erw [if_neg test58] at br58
    let m59 := proceed c.base 58 m58
    obtain ⟨h58,l59⟩ := l58.fall (j:=59) e rfl br58
    have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
    have src59 : m59.regs.get? .x7 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
      simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex59 := Observed.RISCV64.execute_addi (prepared c.base 59 m59) _ (.Regidx 7) (.Regidx 7) 4080 _
      (reg7 _ _ ((prepare_read (by decide)).trans src59)) (put7 _ _)
    let m60 := advanceRegister c.base 59 m59 .x7 (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64)
    obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x7 (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64) rfl (by decide) rfl ex59
    have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
    have lhs60 : m60.regs.get? .x25 = some (c.state) := by
      simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs60 : m60.regs.get? .x5 = some ((g.head)) := by
      simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex60 := Observed.RISCV64.execute_add (prepared c.base 60 m60) _ (.Regidx 5) (.Regidx 25) (.Regidx 5) _ _
      (reg25 _ _ ((prepare_read (by decide)).trans lhs60)) (reg5 _ _ ((prepare_read (by decide)).trans rhs60)) (put5 _ _)
    let m61 := advanceRegister c.base 60 m60 .x5 (c.state + (g.head))
    obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x5 (c.state + (g.head)) rfl (by decide) rfl ex60
    have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
    have ptr61 : m61.regs.get? .x5 = some (c.state+g.head) := by
      simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ok61 : c.readable (c.state+g.head+8) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,fits.1,by simp [word,headEq,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
    have read61 : loadWord p m61 (c.state+g.head+8) = h.length := by
      rw [sameRead p (show m61.mem = t.mem from rfl),headEq]
      exact md.length h xs queue
    let m62 := advanceRegister c.base 61 m61 .x6 (h.length)
    obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=c.state+g.head) (a:=c.state+g.head+8) (word:=h.length) e
      (.Regidx 5) (.Regidx 6) 8 .x6 id rfl ok61 (alignRead e ok61) rfl
      (reg5 _ _ ((prepare_read (by decide)).trans ptr61))
      read61 put6 rfl (by decide) rfl
    have r61 : Recorded c (event c.base 61 (some (c.state+g.head+8,8))) m61 m62 := by
      apply h61.recorded
      change event c.base 61 ((m61.regs.get? .x5).map (fun y => (y + (8#64),8))) = _
      rw [ptr61]; rfl
    have ptr62 : m62.regs.get? .x5 = some (c.state+g.head) := by
      simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ok62 : c.readable (c.state+g.head+16) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,fits.2,by simp [word,headEq,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
    have read62 : loadWord p m62 (c.state+g.head+16) = h.sent := by
      rw [sameRead p (show m62.mem = t.mem from rfl),headEq]
      exact md.sent h xs queue
    let m63 := advanceRegister c.base 62 m62 .x28 (h.sent)
    obtain ⟨h62,l63⟩ := l62.load (j:=63) (ptr:=c.state+g.head) (a:=c.state+g.head+16) (word:=h.sent) e
      (.Regidx 5) (.Regidx 28) 16 .x28 id rfl ok62 (alignRead e ok62) rfl
      (reg5 _ _ ((prepare_read (by decide)).trans ptr62))
      read62 put28 rfl (by decide) rfl
    have r62 : Recorded c (event c.base 62 (some (c.state+g.head+16,8))) m62 m63 := by
      apply h62.recorded
      change event c.base 62 ((m62.regs.get? .x5).map (fun y => (y + (16#64),8))) = _
      rw [ptr62]; rfl
    have lhs63 : m63.regs.get? .x6 = some (h.length) := by
      simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs63 : m63.regs.get? .x28 = some (h.sent) := by
      simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex63 := Observed.RISCV64.execute_sub (prepared c.base 63 m63) _ (.Regidx 28) (.Regidx 6) (.Regidx 24) _ _
      (reg6 _ _ ((prepare_read (by decide)).trans lhs63)) (reg28 _ _ ((prepare_read (by decide)).trans rhs63)) (put24 _ _)
    let m64 := advanceRegister c.base 63 m63 .x24 (h.length - h.sent)
    obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x24 (h.length - h.sent) rfl (by decide) rfl ex63
    have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
    have lhs64 : m64.regs.get? .x24 = some ((h.length - h.sent)) := by
      simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have rhs64 : m64.regs.get? .x7 = some ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64)) := by
      simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have br64 := branch64 e l64 lhs64 rhs64
    dsimp only at br64
    have test64 : ¬(((h.length - h.sent)).toNat < ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64)).toNat) := by rw [gapSub]; exact choice
    erw [if_neg test64] at br64
    let m65 := proceed c.base 64 m64
    obtain ⟨h64,l65⟩ := l64.fall (j:=65) e rfl br64
    have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
    have src65 : m65.regs.get? .x7 = some ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64)) := by
      simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex65 := Observed.RISCV64.execute_addi (prepared c.base 65 m65) _ (.Regidx 7) (.Regidx 24) 0 _
      (reg7 _ _ ((prepare_read (by decide)).trans src65)) (put24 _ _)
    let m66 := advanceRegister c.base 65 m65 .x24 ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64) + 0#64)
    obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x24 ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551600#64) + 0#64) rfl (by decide) rfl ex65
    have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
    have src66 : m66.regs.get? .x21 = some (g.flags) := by
      simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex66 := ShellSize.RISCV64.execute_andi (prepared c.base 66 m66) _ (.Regidx 21) (.Regidx 23) 1 _
      (reg21 _ _ ((prepare_read (by decide)).trans src66)) (put23 _ _)
    let m67 := advanceRegister c.base 66 m66 .x23 (g.flags &&& 1#64)
    obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x23 (g.flags &&& 1#64) rfl (by decide) rfl ex66
    have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
    have src67 : m67.regs.get? .x23 = some ((g.flags &&& 1#64)) := by
      simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
    have ex67 := Observed.RISCV64.execute_addi (prepared c.base 67 m67) _ (.Regidx 23) (.Regidx 23) 1 _
      (reg23 _ _ ((prepare_read (by decide)).trans src67)) (put23 _ _)
    let m68 := advanceRegister c.base 67 m67 .x23 ((g.flags &&& 1#64) + 1#64)
    obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x23 ((g.flags &&& 1#64) + 1#64) rfl (by decide) rfl ex67
    have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
    let m86 := redirect c.base 68 86 m68
    obtain ⟨h68,l86⟩ := jump68 e l68
    have r68 : Recorded c (event c.base 68) m68 m86 := h68.recorded rfl
    have regs : registers c m86 (Edge.dst c.q ⟨.writeCall h xs,g⟩) := by
      refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,?_⟩
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,dataHeader,side] <;> rfl
      · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,dataHeader,amount,gapSub,if_neg choice] <;> rfl
    refine ⟨m86,?_,f.same l86.stable rfl,rfl,l86,?_,regs⟩
    · exact r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (r66 (r67 (r68 (.done _))))))))))))))))
    · simp (disch := decide) only [m86,m68,m67,m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  obtain ⟨m86,lead,frame86,same86,l86,sp86,regs86⟩ := mid
  obtain ⟨p9,p18,p19,p20,p21,p22,p25,p26,p23,p24⟩ := regs86
  simp only [Edge.dst,current,dataHeader,side] at p9 p18 p19 p20 p21 p22 p25 p26 p23 p24
  have agree86 : Agree p c.scratch (model c p s rs (Edge.src ⟨.writeCall h xs,g⟩)) m86 :=
    Delta.same (P:=c.scratch) agree same86
  have src86 : m86.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex86 := GSRpc.RISCV64.execute_slli (prepared c.base 86 m86) _ (.Regidx 22) (.Regidx 11) _ (reg22 _ _ ((prepare_read (by decide)).trans src86)) (put11 _ _)
  let m87 := advanceRegister c.base 86 m86 .x11 (c.q.id <<< (3 : Nat))
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x11 (c.q.id <<< (3 : Nat)) rfl (by decide) rfl ex86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have lhs87 : m87.regs.get? .x11 = some ((c.q.id <<< (3 : Nat))) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have rhs87 : m87.regs.get? .x23 = some (((g.flags &&& 1#64) + 1#64)) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex87 := GossipOutReady.RISCV64.execute_or (prepared c.base 87 m87) _ (.Regidx 23) (.Regidx 11) (.Regidx 11) _ _ (reg11 _ _ ((prepare_read (by decide)).trans lhs87)) (reg23 _ _ ((prepare_read (by decide)).trans rhs87)) (put11 _ _)
  let m88 := advanceRegister c.base 87 m87 .x11 ((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64))
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x11 ((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have src88 : m88.regs.get? .x24 = some (amount c.q g h) := by
    simp (disch := decide) only [m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex88 := Observed.RISCV64.execute_addi (prepared c.base 88 m88) _ (.Regidx 24) (.Regidx 12) 0 _
    (reg24 _ _ ((prepare_read (by decide)).trans src88)) (put12 _ _)
  let m89 := advanceRegister c.base 88 m88 .x12 ((amount c.q g h) + 0#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x12 ((amount c.q g h) + 0#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have src89 : m89.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex89 := Observed.RISCV64.execute_addi (prepared c.base 89 m89) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src89)) (put10 _ _)
  let m90 := advanceRegister c.base 89 m89 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have ptr90 : m90.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have val90 : m90.regs.get? .x11 = some (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64))) := by
    simp (disch := decide) only [m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  let m91 := storeAdvanced p c.base 90 m90 (c.frame+144) (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)))
  have ok90 : c.writable (c.frame+144) := .inl ⟨144,by decide,by decide,rfl⟩
  obtain ⟨h90,l91⟩ := l90.store (j:=91) (word:=((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64))) (ptr:=c.frame) (a:=c.frame+144) e
    (.Regidx 11) (.Regidx 2) 144 rfl ok90 (alignWrite e ok90) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr90))
    (reg11 _ _ ((prepare_read (by decide)).trans val90)) rfl
  have r90 : Recorded c (event c.base 90 (some (c.frame+144,8))) m90 m91 := by
    apply h90.recorded
    change event c.base 90 ((m90.regs.get? .x2).map (fun y => (y + (144#64),8))) = _
    rw [ptr90]; rfl
  have prior90 : Delta p c.rest m86 m90 := (Delta.refl p c.rest m86).same rfl
  have delta90 : Delta p c.rest m86 m91 :=
    (Delta.set e prior90 ok90 (tailWord c 144 (by decide) (by decide)) (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)))).same rfl
  have ptr91 : m91.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have val91 : m91.regs.get? .x12 = some (((amount c.q g h) + 0#64)) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  let m92 := storeAdvanced p c.base 91 m91 (c.frame+152) (((amount c.q g h) + 0#64))
  have ok91 : c.writable (c.frame+152) := .inl ⟨152,by decide,by decide,rfl⟩
  obtain ⟨h91,l92⟩ := l91.store (j:=92) (word:=((amount c.q g h) + 0#64)) (ptr:=c.frame) (a:=c.frame+152) e
    (.Regidx 12) (.Regidx 2) 152 rfl ok91 (alignWrite e ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr91))
    (reg12 _ _ ((prepare_read (by decide)).trans val91)) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+152,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map (fun y => (y + (152#64),8))) = _
    rw [ptr91]; rfl
  have prior91 : Delta p c.rest m86 m91 := delta90.same rfl
  have delta91 : Delta p c.rest m86 m92 :=
    (Delta.set e prior91 ok91 (tailWord c 152 (by decide) (by decide)) (((amount c.q g h) + 0#64))).same rfl
  have ptr92 : m92.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have val92 : m92.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  let m93 := storeAdvanced p c.base 92 m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))
  have ok92 : c.writable (c.frame+208) := .inl ⟨208,by decide,by decide,rfl⟩
  obtain ⟨h92,l93⟩ := l92.store (j:=93) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+208) e
    (.Regidx 10) (.Regidx 2) 208 rfl ok92 (alignWrite e ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr92))
    (reg10 _ _ ((prepare_read (by decide)).trans val92)) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+208,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map (fun y => (y + (208#64),8))) = _
    rw [ptr92]; rfl
  have prior92 : Delta p c.rest m86 m92 := delta91.same rfl
  have delta92 : Delta p c.rest m86 m93 :=
    (Delta.set e prior92 ok92 (tailWord c 208 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src93 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex93 := Observed.RISCV64.execute_addi (prepared c.base 93 m93) _ (.Regidx 2) (.Regidx 10) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src93)) (put10 _ _)
  let m94 := advanceRegister c.base 93 m93 .x10 (c.frame + 144#64)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x10 (c.frame + 144#64) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have src94 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24] <;> rfl
  have ex94 := Observed.RISCV64.execute_addi (prepared c.base 94 m94) _ (.Regidx 2) (.Regidx 11) 160 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src94)) (put11 _ _)
  let m95 := advanceRegister c.base 94 m94 .x11 (c.frame + 160#64)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x11 (c.frame + 160#64) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  let m96 := enterD95 c.base m95
  obtain ⟨h95,st⟩ := transferD95 e l95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.writeCall h xs,g⟩) m96 := by
    simp only [traceAt,if_neg choice,List.append_cons,List.nil_append]
    have last : Segment c.base c.caller m86 (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [86, 87, 88, 89, 90, 91, 92, 93, 94, 95]) m96 :=
      r86 (r87 (r88 (r89 (r90 (r91 (r92 (r93 (r94 (r95 (.done _))))))))))
    exact lead.append last
  have regs : registers c m96 (Edge.dst c.q ⟨.writeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,?_⟩
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,dataHeader,side] <;> rfl
    · simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Edge.dst,dataHeader] <;> rfl
  have args : Args (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.header (writing c.q g h))) m96 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD95 c.base m95).regs.get? .x1 = some (c.base+384)
      rw [enterD95,read_put_other _ _ _ _ (by decide),read_put,linkD95]
    · change m96.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m96.regs.get? .x10 = some (c.frame+144)
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m96.regs.get? .x11 = some (c.frame+144+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD95_other,sp86,p9,p18,p19,p20,p21,p22,p25,p26,p23,p24,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro pos t he; cases he
  have back144 : loadWord p m96 (c.frame+144) = ((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)) := by
    erw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok92 144 208 (by decide) (by decide) rfl]
    erw [sameRead p (show m92.mem = (storeWord p m91 (c.frame+152) (((amount c.q g h) + 0#64))).mem from rfl),stackAfter e _ _ ok91 144 152 (by decide) (by decide) rfl]
    rw [sameRead p (show m91.mem = (storeWord p m90 (c.frame+144) (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)))).mem from rfl)]
    exact latest e m90 ok90 (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)))
  have back152 : loadWord p m96 (c.frame+152) = ((amount c.q g h) + 0#64) := by
    erw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok92 152 208 (by decide) (by decide) rfl]
    rw [sameRead p (show m92.mem = (storeWord p m91 (c.frame+152) (((amount c.q g h) + 0#64))).mem from rfl)]
    exact latest e m91 ok91 (((amount c.q g h) + 0#64))
  have back208 : loadWord p m96 (c.frame+208) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m96.mem = (storeWord p m92 (c.frame+208) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m92 ok92 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.header (writing c.q g h))) (loadWord p m96) c.buffers.args := by
    simp at back144 back152
    simp [packed,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,reset,closing,opening,writing,
      resetHeader,closeHeader,openHeader,key,side,back144,back152,dataHeader]
  have frameOut : Frame c p s m96 := frame86.more e st (delta92.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.writeCall h xs,g⟩) m96 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((agree86.localStore (localWord e 144 (by decide) (by decide)) (((c.q.id <<< (3 : Nat)) ||| ((g.flags &&& 1#64) + 1#64)))).localStore (localWord e 152 (by decide) (by decide)) (((amount c.q g h) + 0#64))).localStore (localWord e 208 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (writing c.q g h)) = .header r → loadWord p m96 (c.buffers.args+64) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back208
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (writing c.q g h))) rfl frameOut regs args pack pos (by intro eq; cases eq) same
  exact ⟨u,⟨m96,seg,call⟩,next⟩

end Libp2p.MplexEmit.RISCV64
