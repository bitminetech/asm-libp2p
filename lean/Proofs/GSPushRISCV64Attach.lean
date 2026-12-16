import Proofs.GSPushRISCV64Chunk
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def complete (c : Call) (p : Mapping) (s : Machine) :=
  enqueue (storeWord p) c.state c.input c.q (spills c p s)

theorem commit (e : Boundary c p s) (ok : accept c.q) :
    loadWord p (complete c p s) c.frame = c.caller ∧ Footprint c p s (complete c p s) := by
  have a := linkCell e.valid ok c.state
  have b : Cell c.state c.q (stream c.state c.q+96) :=
    streamCell e.valid ok.1 c.state 96 (by decide) (by decide)
  have d : Cell c.state c.q (stream c.state c.q+104) :=
    streamCell e.valid ok.1 c.state 104 (by decide) (by decide)
  unfold complete enqueue
  constructor
  · have l := preserveLink (v:=c.q.heap.offset) e (.inr a) (spilledLink e)
    have j := preserveLink (v:=c.q.heap.offset) e (.inr b) l
    have y := preserveLink (v:=c.q.queued+c.q.length) e (.inr d) j
    exact preserveLink (a:=c.input+8) (v:=1) e (.inl rfl) y
  have base : Footprint c p s (spills c p s) :=
    footWrite (t:=s) (a:=c.frame) e (.inl rfl) c.caller (fun _ _ => rfl)
  have l := footWrite e (.inr (.inr a)) c.q.heap.offset base
  have j := footWrite e (.inr (.inr b)) c.q.heap.offset l
  have y := footWrite e (.inr (.inr d)) (c.q.queued+c.q.length) j
  exact footWrite (a:=c.input+8) e (.inr (.inl rfl)) 1 y

theorem attach (e : Boundary c p s) (ok : accept c.q) (h : Probe c p s t 31)
    (filled : Loaded c t (link c.state c.q)) :
    ∃ u, Segment c.base c.caller t (attachPhase c) u ∧ Live c p s u 40 ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (complete c p s).mem := by
  let m31 := t
  obtain ⟨l31,_,arg,sp,mem⟩ := h
  obtain ⟨st,qu,ch,lk⟩ := filled
  have v31 : m31.regs.get? .x30 = some (c.q.heap.offset) := ch
  have p31 : m31.regs.get? .x5 = some (link c.state c.q) := lk
  have ok31 : c.writable (link c.state c.q) := (.inr (.inr (linkCell e.valid ok c.state)))
  let m32 := storeAdvanced p c.base 31 m31 (link c.state c.q) (c.q.heap.offset)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=link c.state c.q) (a:=link c.state c.q) (word:=c.q.heap.offset) e
    (.Regidx 30) (.Regidx 5) 0 rfl ok31 (alignWrite e ok31) (BitVec.add_zero _)
    (reg5 _ _ ((prepare_read (by decide)).trans p31))
    (reg30 _ _ ((prepare_read (by decide)).trans v31)) rfl
  have r31 : Recorded c (event c.base 31 (some (link c.state c.q,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x5).map (fun x => (x + 0#64,8))) = _
    rw [p31]; simp only [Option.map_some,BitVec.add_zero]
  have v32 : m32.regs.get? .x30 = some (c.q.heap.offset) := by
    simp (disch := decide) only [m32,m31,go_other,proceeded,redirected,advance_other,store_other,advance_known,ch]
  have p32 : m32.regs.get? .x28 = some (stream c.state c.q) := by
    simp (disch := decide) only [m32,m31,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have ok32 : c.writable (stream c.state c.q+96) := (.inr (.inr (streamCell e.valid ok.1 c.state 96 (by decide) (by decide))))
  let m33 := storeAdvanced p c.base 32 m32 (stream c.state c.q+96) (c.q.heap.offset)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=stream c.state c.q) (a:=stream c.state c.q+96) (word:=c.q.heap.offset) e
    (.Regidx 30) (.Regidx 28) 96 rfl ok32 (alignWrite e ok32) rfl
    (reg28 _ _ ((prepare_read (by decide)).trans p32))
    (reg30 _ _ ((prepare_read (by decide)).trans v32)) rfl
  have r32 : Recorded c (event c.base 32 (some (stream c.state c.q+96,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x28).map (fun x => (x + 96#64,8))) = _
    rw [p32]; rfl
  have v33 : m33.regs.get? .x29 = some (c.q.queued+c.q.length) := by
    simp (disch := decide) only [m33,m32,m31,go_other,proceeded,redirected,advance_other,store_other,advance_known,qu]
  have p33 : m33.regs.get? .x28 = some (stream c.state c.q) := by
    simp (disch := decide) only [m33,m32,m31,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have ok33 : c.writable (stream c.state c.q+104) := (.inr (.inr (streamCell e.valid ok.1 c.state 104 (by decide) (by decide))))
  let m34 := storeAdvanced p c.base 33 m33 (stream c.state c.q+104) (c.q.queued+c.q.length)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=stream c.state c.q) (a:=stream c.state c.q+104) (word:=c.q.queued+c.q.length) e
    (.Regidx 29) (.Regidx 28) 104 rfl ok33 (alignWrite e ok33) rfl
    (reg28 _ _ ((prepare_read (by decide)).trans p33))
    (reg29 _ _ ((prepare_read (by decide)).trans v33)) rfl
  have r33 : Recorded c (event c.base 33 (some (stream c.state c.q+104,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x28).map (fun x => (x + 104#64,8))) = _
    rw [p33]; rfl
  have add34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _
    (.Regidx 0) (.Regidx 5) (1) (0) rfl (put5 _ _)
  let m35 := advanceRegister c.base 34 m34 .x5 (1)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x5 (1) rfl (by decide) rfl add34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have v35 : m35.regs.get? .x5 = some (1) := by
    simp (disch := decide) only [m35,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have p35 : m35.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,go_other,proceeded,redirected,advance_other,store_other,advance_known,arg]
  have ok35 : c.writable (c.input+8) := (.inr (.inl rfl))
  let m36 := storeAdvanced p c.base 35 m35 (c.input+8) (1)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.input) (a:=c.input+8) (word:=1) e
    (.Regidx 5) (.Regidx 11) 8 rfl ok35 (alignWrite e ok35) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p35))
    (reg5 _ _ ((prepare_read (by decide)).trans v35)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.input+8,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [p35]; rfl
  have add36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m37 := advanceRegister c.base 36 m36 .x10 (0)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x10 (0) rfl (by decide) rfl add36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  let m40 := redirect c.base 37 40 m37
  obtain ⟨h37,l40⟩ := l37.taken (j:=40) e (branch37 e l37)
  have r37 : Recorded c (event c.base 37) m37 m40 := h37.recorded rfl
  refine ⟨m40,r31 ( r32 ( r33 ( r34 ( r35 ( r36 ( r37 ( .done _))))))),l40,?_,?_,?_⟩
  · simp (disch := decide) only [m40,m37,m36,m35,m34,m33,m32,m31,redirected,advance_other,store_other,sp]
  · simp (disch := decide) only [m40,m37,redirected,advance_known]; rfl
  let a := storeWord p (spills c p s) (link c.state c.q) c.q.heap.offset
  let b := storeWord p a (stream c.state c.q+96) c.q.heap.offset
  let d := storeWord p b (stream c.state c.q+104) (c.q.queued+c.q.length)
  have ma : m32.mem = a.mem := storeEq (a:=link c.state c.q) (v:=c.q.heap.offset) p mem
  have mb : m33.mem = b.mem := storeEq (a:=stream c.state c.q+96) (v:=c.q.heap.offset) p ma
  have md : m35.mem = d.mem := storeEq (a:=stream c.state c.q+104) (v:=c.q.queued+c.q.length) p mb
  have mv : m36.mem = (storeWord p d (c.input+8) 1).mem := storeEq (a:=c.input+8) (v:=1) p md
  exact mv
end Libp2p.GSPush.RISCV64
