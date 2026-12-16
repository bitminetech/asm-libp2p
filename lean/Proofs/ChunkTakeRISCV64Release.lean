import Proofs.ChunkTakeRISCV64Book
import Proofs.ChunkTakeRISCV64Nested
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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



theorem shortRun (e : Boundary c p s) (h : Booked c p s t 31) :
    ∃ u, Segment c.base c.caller t (partialHead c) u ∧ Live c p s u 39 ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (updated c p s).mem := by
  let m31 := t
  have l31 := h.live
  have add31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m32 := advanceRegister c.base 31 m31 .x10 (0#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x10 (0#64) rfl (by decide) rfl add31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl

  let m33 := redirect c.base 32 39 m32
  obtain ⟨h32,l33⟩ := l32.taken (j:=39) e (branch32 e l32)
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  refine ⟨m33,r31 (r32 (.done _)),l33,?_,?_,h.mem⟩
  all_goals simp (disch := decide) only [m33,m32,m31,redirected,advance_other,advance_known,h.sp]

theorem release (e : Boundary c p s) (h : Booked c p s t 33) :
    ∃ u, Segment c.base c.caller t (removeHead c ++ (if c.q.next = -1 then clearTail c else []) ++
      releasePhase c) u ∧ Staged c p s u := by
  let m33 := t
  obtain ⟨l33,st,arg,sp,ch,len,sent,streamReg,mem⟩ := h

  have next : loadWord p t (chunk c.state c.q) = c.q.next := by rw [sameRead p mem]; exact nextWord e
  have cc := chunkCell e.valid c.state 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at cc
  have p33 : m33.regs.get? .x14 = some (chunk c.state c.q) := ch
  have ok33 : c.readable (chunk c.state c.q) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (cc)))))⟩
  let m34 := advanceRegister c.base 33 m33 .x13 (c.q.next)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=chunk c.state c.q) (a:=chunk c.state c.q) (word:=c.q.next) e
    (.Regidx 14) (.Regidx 13) 0 .x13 id rfl ok33 (alignRead e ok33) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans p33)) next put13 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (chunk c.state c.q,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x14).map (fun x => (x + (0#64),8))) = _
    rw [p33]; simp only [Option.map_some,BitVec.add_zero]
  have v34 : m34.regs.get? .x13 = some (c.q.next) := by
    simp (disch := decide) only [m34,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have p34 : m34.regs.get? .x12 = some (stream c.state c.q) := by
    simp (disch := decide) only [m34,go_other,proceeded,redirected,advance_other,store_other,advance_known,m33,streamReg]
  have ok34 : c.writable (stream c.state c.q+88) := (.inr (.inr (streamCell e.valid _ 88 (by decide) (by decide))))
  let m35 := storeAdvanced p c.base 34 m34 (stream c.state c.q+88) (c.q.next)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=stream c.state c.q) (a:=stream c.state c.q+88) (word:=c.q.next) e
    (.Regidx 13) (.Regidx 12) 88 rfl ok34 (alignWrite e ok34) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p34))
    (reg13 _ _ ((prepare_read (by decide)).trans v34)) rfl
  have r34 : Recorded c (event c.base 34 (some (stream c.state c.q+88,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x12).map (fun x => (x + 88#64,8))) = _
    rw [p34]; rfl
  have add35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _
    (.Regidx 0) (.Regidx 5) (-1) (0) rfl (put5 _ _)
  let m36 := advanceRegister c.base 35 m35 .x5 (-1#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x5 (-1#64) rfl (by decide) rfl add35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have v36 : m36.regs.get? .x13 = some (c.q.next) := by
    simp (disch := decide) only [m36,m35,m34,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have neg36 : m36.regs.get? .x5 = some (-1#64) := advance_known _ _ _ _ _ (by decide)
  let m37 := go c.base 36 38 m36 (c.q.next ≠ -1)
  obtain ⟨h36,l37⟩ := l36.choose (j:=38) (k:=37) e rfl (c.q.next ≠ -1)
    (branch36 e l36 v36 neg36)
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl

  have mh := storeEq mem (stream c.state c.q+88) c.q.next p
  have mhead : m37.mem = (storeWord p (updated c p s) (stream c.state c.q+88) c.q.next).mem :=
    (go_mem _ _ _ _ _).trans mh
  have run : ∃ v, Segment c.base c.caller m37 (if c.q.next = -1 then clearTail c else []) v ∧
      Live c p s v 38 ∧ v.mem = (saved c p s).mem ∧ v.regs.get? .x2 = some c.frame ∧
      v.regs.get? .x10 = some c.state ∧ v.regs.get? .x11 = some c.input := by
    by_cases empty : c.q.next = -1
    · rw [if_pos empty]
      rw [if_neg (fun ne : c.q.next ≠ -1 => ne empty)] at l37
      have v37 : m37.regs.get? .x13 = some (c.q.next) := by
        simp (disch := decide) only [m37,m36,m35,m34,go_other,proceeded,redirected,advance_other,store_other,advance_known]
      have p37 : m37.regs.get? .x12 = some (stream c.state c.q) := by
        simp (disch := decide) only [m37,m36,m35,m34,go_other,proceeded,redirected,advance_other,store_other,advance_known,m33,streamReg]
      have ok37 : c.writable (stream c.state c.q+96) := (.inr (.inr (streamCell e.valid _ 96 (by decide) (by decide))))
      let m38 := storeAdvanced p c.base 37 m37 (stream c.state c.q+96) (c.q.next)
      obtain ⟨h37,l38⟩ := l37.store (j:=38) (ptr:=stream c.state c.q) (a:=stream c.state c.q+96) (word:=c.q.next) e
        (.Regidx 13) (.Regidx 12) 96 rfl ok37 (alignWrite e ok37) rfl
        (reg12 _ _ ((prepare_read (by decide)).trans p37))
        (reg13 _ _ ((prepare_read (by decide)).trans v37)) rfl
      have r37 : Recorded c (event c.base 37 (some (stream c.state c.q+96,8))) m37 m38 := by
        apply h37.recorded
        change event c.base 37 ((m37.regs.get? .x12).map (fun x => (x + 96#64,8))) = _
        rw [p37]; rfl

      refine ⟨m38,r37 (.done _),l38,?_,?_,?_,?_⟩
      · simp only [saved,detach,if_pos empty]
        exact storeEq mhead (stream c.state c.q+96) c.q.next p
      all_goals simp (disch := decide) only [m38,m37,m36,m35,m34,m33,go_other,advance_other,store_other,st,arg,sp]
    rw [if_neg empty]
    rw [if_pos empty] at l37
    refine ⟨m37,.done _,l37,?_,?_,?_,?_⟩
    · simp only [saved,detach,if_neg empty]; exact mhead
    all_goals simp (disch := decide) only [m37,m36,m35,m34,m33,go_other,advance_other,store_other,st,arg,sp]
  obtain ⟨v,sg,live,mu,sp',st',arg'⟩ := run
  obtain ⟨h38,stable⟩ := transfer e live
  have r38 : Recorded c (event c.base 38) v (enterLeaf c.base v) := h38.recorded rfl
  have front : Segment c.base c.caller t (removeHead c) m37 := r33 ( r34 ( r35 ( r36 ( .done _))))
  refine ⟨_,(front.append sg).append (r38 (.done _)),stable,mu,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  all_goals simp (disch := decide) only [enter_other,st',arg',sp',Call.leaf]


end Libp2p.ChunkTake.RISCV64
