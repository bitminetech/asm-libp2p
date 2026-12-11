import Proofs.MplexHeaderRISCV64Concurrency

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine address_offset region_contains_offset)

theorem prologue {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    ∃ a b c d call, ClosedStep p base input out sp 0 s a ∧ ClosedStep p base input out sp 1 a b ∧ ClosedStep p base input out sp 2 b c ∧
      ClosedStep p base input out sp 3 c d ∧ ClosedStep p base input out sp 4 d call ∧
      Stable p s call ∧ ImageMapped (p.view call) base ∧ Saved p call input out sp link ∧
      call.regs.get? .x2 = some (privateStack sp) ∧ Outside p s call [stackRegion sp] ∧
      VarintPut.RISCV64.Entry p call (writer base) input out (sequential base 4)
        [inputRegion input] (outputRegion out) := by
  let a := advanceReg base 0 s .x2 (privateStack sp)
  let b := saveWord p base 1 a (privateStack sp + 24#64) link
  let c := saveWord p base 2 b (privateStack sp) input
  let d := saveWord p base 3 c (privateStack sp + 8#64) out
  let call := branchToWriter base 4 d
  obtain ⟨_, sa, aLink⟩ := initial_stage e
  have pa : a.regs.get? .PC = some (sitePC base 1) :=
    (advanceReg_pc base 0 s .x2 _).trans (congrArg some (next_site base 0))
  have savedLink : (prepare base 1 a).regs.get? .x1 = some link :=
    (read_put_other _ _ _ _ (by decide)).trans aLink
  have l1 : Span (stackRegion sp) (privateStack sp + 24#64) 8 := stack_word e.stackValid (offset := 24) (by decide)
  have l2 : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word e.stackValid (offset := 0) (by decide)
  have l3 : Span (stackRegion sp) (privateStack sp + 8#64) 8 := stack_word e.stackValid (offset := 8) (by decide)
  have al0 : (privateStack sp).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using aligned_stack_lane e.stackAligned 0 (by decide)
  obtain ⟨_, sb⟩ := CallStage.store e sa 1 pa (.Regidx 1) 24 link rfl (read_link _ _ savedLink) l1
    (aligned_stack_lane e.stackAligned 24 (by decide)) rfl
  have pb : b.regs.get? .PC = some (sitePC base 2) :=
    (read_put _ _ _).trans (congrArg some (next_site base 1))
  have savedIn : (prepare base 2 b).regs.get? .x10 = some input :=
    (read_put_other _ _ _ _ (by decide)).trans sb.inputPtr
  obtain ⟨_, sc⟩ := CallStage.store e sb 2 pb (.Regidx 10) 0 input rfl
    (read_input _ _ savedIn) l2 al0 (BitVec.add_zero _)
  have pc : c.regs.get? .PC = some (sitePC base 3) :=
    (read_put _ _ _).trans (congrArg some (next_site base 2))
  have savedOut : (prepare base 3 c).regs.get? .x11 = some out :=
    (read_put_other _ _ _ _ (by decide)).trans sc.outputPtr
  obtain ⟨_, sd⟩ := CallStage.store e sc 3 pc (.Regidx 11) 8 out rfl
    (read_output _ _ savedOut) l3 (aligned_stack_lane e.stackAligned 8 (by decide)) rfl
  have pd : d.regs.get? .PC = some (sitePC base 4) :=
    (read_put _ _ _).trans (congrArg some (next_site base 3))
  obtain ⟨_, stableCall, dImage, atSP, wr⟩ := CallStage.enterFirstWriter e sd pd
  have t1 := e.store_closed sa 1 pa (.Regidx 1) 24 link rfl (fun u regEq =>
    read_link _ _ (by rw [prepare, read_put_other _ _ _ _ (by decide), regEq]; exact aLink))
    l1 (aligned_stack_lane e.stackAligned 24 (by decide)) rfl
  have t2 := e.store_closed sb 2 pb (.Regidx 10) 0 input rfl (fun u regEq =>
    read_input _ _ (by rw [prepare, read_put_other _ _ _ _ (by decide), regEq]; exact sb.inputPtr))
    l2 al0 (BitVec.add_zero _)
  have t3 := e.store_closed sc 3 pc (.Regidx 11) 8 out rfl (fun u regEq =>
    read_output _ _ (by rw [prepare, read_put_other _ _ _ _ (by decide), regEq]; exact sc.outputPtr))
    l3 (aligned_stack_lane e.stackAligned 8 (by decide)) rfl
  exact ⟨a, b, c, d, call, e.enter_closed, t1, t2, t3, e.call1_closed sd.stable sd.image pd, stableCall, dImage, saved_preamble (t := a) e, atSP,
    (Outside.same rfl).trans (preamble_frame (t := a) e), wr⟩

omit placement in
theorem Saved.afterWriter {p : Placement} {call returned : Machine}
    {input out sp link : Address} (saved : Saved p call input out sp link)
    (separate : physicalApart p (stackRegion sp) (outputRegion out))
    (valid : (stackRegion sp).Valid)
    (frame : VarintPut.RISCV64.Frame p (outputRegion out) call returned) :
    Saved p returned input out sp link := by
  have preserved (offset : Nat) (within : offset + 8 ≤ 32) :
      mappedBytes (p.view returned) (privateStack sp + BitVec.ofNat 64 offset) 8 =
      mappedBytes (p.view call) (privateStack sp + BitVec.ofNat 64 offset) 8 := by
    apply mapped_equal
    intro i hi
    apply frame.view_outside
    intro a belongs clash
    exact separate _ (stack_word valid within i hi) a belongs clash.symm
  have start : mappedBytes (p.view returned) (privateStack sp) 8 = mappedBytes (p.view call) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using preserved 0 (by decide)
  exact ⟨start.trans saved.inputWord, (preserved 8 (by decide)).trans saved.outputWord,
    (preserved 24 (by decide)).trans saved.linkWord⟩

theorem Entry.wrapper_afterWriter {p : Placement} {s call returned : Machine}
    {base input out sp link : Address} (e : Entry p s base input out sp link)
    (loaded : ImageMapped (p.view call) base)
    (frame : VarintPut.RISCV64.Frame p (outputRegion out) call returned) :
    ImageMapped (p.view returned) base := by
  intro i hi
  rw [frame.view_outside]
  · exact loaded i hi
  · intro a inside
    exact e.outputCode a inside _ (region_contains_offset _ e.codeValid i
      (by change i < executableExtent; have := wrapper_extent; omega))

omit placement in
private theorem write_x10 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 10) v).run s = .ok () (put s .x10 v) := rfl

omit placement in
private theorem write_x11 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 11) v).run s = .ok () (put s .x11 v) := rfl

omit placement in
private theorem write_x1 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 1) v).run s = .ok () (put s .x1 v) := rfl

omit placement in
private theorem aligned_advance (a : Address) (n : Nat) (aligned : a.toNat % 8 = 0)
    (multiple : n % 8 = 0) : (a + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

omit placement in
private theorem extent_advance (a : Address) (n width : Nat) (bound : a.toNat + n + width ≤ 2^64)
    (positive : width > 0) : (a + BitVec.ofNat 64 n).toNat + width ≤ 2^64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : a.toNat + n < 2^64)]
  exact bound

private theorem reload_input {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (loaded : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 5)) :
    ClosedStep p base input out sp 5 t (advanceReg base 5 t .x10 input) ∧
      Stable p s (advanceReg base 5 t .x10 input) := by
  have loan : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word e.stackValid (offset := 0) (by decide)
  have aligned : (privateStack sp).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using aligned_stack_lane e.stackAligned 0 (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable loaded 5 pc) (.Regidx 10) .x10 id 0 rfl rfl
    (by decide) (write_x10 _) spAt aligned loan (BitVec.add_zero _)
  rw [saved.inputWord] at h
  have closed := e.load_closed stable loaded 5 pc (.Regidx 10) .x10 id 0 rfl rfl
    (by decide) (fun u => write_x10 (prepare base 5 u)) spAt loan aligned (BitVec.add_zero _)
  rw [saved.inputWord] at closed
  exact ⟨closed, h.2⟩

private theorem reload_output {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (loaded : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 6)) :
    ClosedStep p base input out sp 6 t (advanceReg base 6 t .x11 out) ∧
      Stable p s (advanceReg base 6 t .x11 out) := by
  have loan : Span (stackRegion sp) (privateStack sp + 8#64) 8 :=
    stack_word e.stackValid (offset := 8) (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable loaded 6 pc) (.Regidx 11) .x11 id 8 rfl rfl
    (by decide) (write_x11 _) spAt (aligned_stack_lane e.stackAligned 8 (by decide)) loan rfl
  rw [saved.outputWord] at h
  have closed := e.load_closed stable loaded 6 pc (.Regidx 11) .x11 id 8 rfl rfl
    (by decide) (fun u => write_x11 (prepare base 6 u)) spAt loan (aligned_stack_lane e.stackAligned 8 (by decide)) rfl
  rw [saved.outputWord] at closed
  exact ⟨closed, h.2⟩

private theorem enterSecondWriter {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t)
    (image : ImageMapped (p.view t) base)
    (writerImage : VarintPut.RISCV64.ImageMapped (p.view t) (writer base))
    (pc : t.regs.get? .PC = some (sitePC base 9))
    (inAt : t.regs.get? .x10 = some (input + 8#64)) (outAt : t.regs.get? .x11 = some (out + 24#64))
    (spAt : t.regs.get? .x2 = some (privateStack sp)) :
    let call := branchToWriter base 9 t
    fetchedStep base 9 t call ∧ Stable p s call ∧
      call.regs.get? .x2 = some (privateStack sp) ∧
      VarintPut.RISCV64.Entry p call (writer base) (input + 8#64) (out + 24#64) (sequential base 9)
        [inputRegion input] (outputRegion out) := by
  let call := branchToWriter base 9 t
  have stableCall := stable.branchWithLink base 9
  have t9 := call_second_writer (e.ready stable image 9 pc)
    (e.boundary.profile _ (stable.prepare base 9)).compressed e.writerTarget
  have inLoan : Span (inputRegion input) (input + 8#64) 8 :=
    inside_region e.inputValid (offset := 8) (width := 8) (by change 8 + 8 ≤ 16; decide)
  have outLoan : Span (outputRegion out) (out + 24#64) 24 :=
    inside_region e.outputValid (offset := 24) (width := 24) (by change 24 + 24 ≤ 48; decide)
  have inExtent : (input + 8#64).toNat + 8 ≤ 2^64 :=
    extent_advance input 8 8 (by exact e.inputValid) (by decide)
  have outExtent : (out + 24#64).toNat + 8 ≤ 2^64 :=
    extent_advance out 24 8 (by have h := e.outputValid; change out.toNat + 48 ≤ 2^64 at h; omega) (by decide)
  have atIn : call.regs.get? .x10 = some (input + 8#64) :=
    (branchToWriter_keep base 9 t .x10 (by decide) (by decide) (by decide)).trans inAt
  have atOut : call.regs.get? .x11 = some (out + 24#64) :=
    (branchToWriter_keep base 9 t .x11 (by decide) (by decide) (by decide)).trans outAt
  have atSP : call.regs.get? .x2 = some (privateStack sp) :=
    (branchToWriter_keep base 9 t .x2 (by decide) (by decide) (by decide)).trans spAt
  have wr := e.boundary.writerEntry stableCall e.writerValid writerImage e.writerAligned
    (branchToWriter_pc base 9 t) atIn atOut (branchToWriter_link base 9 t) atSP
    (aligned_advance input 8 e.inputAligned (by decide)) (aligned_advance out 24 e.outputAligned (by decide))
    (stack_alignment e.stackAligned) inExtent outExtent e.secondContinuation
    ⟨inputRegion input, by simp, inLoan⟩ outLoan
    (fun i hi j hj => e.inputOutput _ (inLoan i hi) _ (outLoan j hj)) e.secondOutside
  exact ⟨t9, stableCall, atSP, wr⟩

theorem second_setup {p : Placement} {s f : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s f) (saved : Saved p f input out sp link)
    (image : ImageMapped (p.view f) base)
    (writerImage : VarintPut.RISCV64.ImageMapped (p.view f) (writer base))
    (pc : f.regs.get? .PC = some (sequential base 4))
    (spAt : f.regs.get? .x2 = some (privateStack sp)) :
    ∃ a b c d call, ClosedStep p base input out sp 5 f a ∧ ClosedStep p base input out sp 6 a b ∧ ClosedStep p base input out sp 7 b c ∧
      ClosedStep p base input out sp 8 c d ∧ ClosedStep p base input out sp 9 d call ∧
      Stable p s call ∧ call.mem = f.mem ∧ call.regs.get? .x2 = some (privateStack sp) ∧
      VarintPut.RISCV64.Entry p call (writer base) (input + 8#64) (out + 24#64) (sequential base 9)
        [inputRegion input] (outputRegion out) := by
  let a := advanceReg base 5 f .x10 input
  let b := advanceReg base 6 a .x11 out
  let c := advanceReg base 7 b .x10 (input + 8#64)
  let d := advanceReg base 8 c .x11 (out + 24#64)
  let call := branchToWriter base 9 d
  obtain ⟨t5, sa⟩ := reload_input e stable saved spAt image (pc.trans (congrArg some (next_site base 4)))
  have pa : a.regs.get? .PC = some (sitePC base 6) :=
    (advanceReg_pc base 5 f .x10 input).trans (congrArg some (next_site base 5))
  have asp : a.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 5 f .x10 .x2 input (by decide) (by decide) (by decide)).trans spAt
  have aSaved : Saved p a input out sp link := ⟨saved.inputWord, saved.outputWord, saved.linkWord⟩
  obtain ⟨t6, sb⟩ := reload_output e sa aSaved asp image pa
  have pb : b.regs.get? .PC = some (sitePC base 7) :=
    (advanceReg_pc base 6 a .x11 out).trans (congrArg some (next_site base 6))
  have bx10 : b.regs.get? .x10 = some input :=
    (advanceReg_keep base 6 a .x11 .x10 out (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 5 f .x10 input (by decide))
  have t7 := e.input_closed sb image pb bx10
  have sc : Stable p s c := (((sb.prepare base 7).put .x10 _ rfl).put .PC _ rfl)
  have pC : c.regs.get? .PC = some (sitePC base 8) :=
    (advanceReg_pc base 7 b .x10 _).trans (congrArg some (next_site base 7))
  have cx11 : c.regs.get? .x11 = some out :=
    (advanceReg_keep base 7 b .x10 .x11 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 6 a .x11 out (by decide))
  have t8 := e.output_closed sc image pC cx11
  have sd : Stable p s d := (((sc.prepare base 8).put .x11 _ rfl).put .PC _ rfl)
  have pd : d.regs.get? .PC = some (sitePC base 9) :=
    (advanceReg_pc base 8 c .x11 _).trans (congrArg some (next_site base 8))
  have dx10 : d.regs.get? .x10 = some (input + 8#64) :=
    (advanceReg_keep base 8 c .x11 .x10 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 7 b .x10 _ (by decide))
  have dx11 : d.regs.get? .x11 = some (out + 24#64) := advanceReg_value base 8 c .x11 _ (by decide)
  have dsp : d.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 8 c .x11 .x2 _ (by decide) (by decide) (by decide)).trans
      ((advanceReg_keep base 7 b .x10 .x2 _ (by decide) (by decide) (by decide)).trans
        ((advanceReg_keep base 6 a .x11 .x2 _ (by decide) (by decide) (by decide)).trans asp))
  obtain ⟨_, stableCall, callSP, wr⟩ := enterSecondWriter e sd image writerImage pd dx10 dx11 dsp
  exact ⟨a, b, c, d, call, t5, t6, t7, t8, e.call2_closed sd image pd, stableCall, rfl, callSP, wr⟩

private theorem reload_link {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (image : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 10)) :
    ClosedStep p base input out sp 10 t (advanceReg base 10 t .x1 link) ∧
      Stable p s (advanceReg base 10 t .x1 link) := by
  have loan : Span (stackRegion sp) (privateStack sp + 24#64) 8 :=
    stack_word e.stackValid (offset := 24) (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable image 10 pc) (.Regidx 1) .x1 id 24 rfl rfl
    (by decide) (write_x1 _) spAt (aligned_stack_lane e.stackAligned 24 (by decide)) loan rfl
  rw [saved.linkWord] at h
  have closed := e.load_closed stable image 10 pc (.Regidx 1) .x1 id 24 rfl rfl
    (by decide) (fun u => write_x1 (prepare base 10 u)) spAt loan (aligned_stack_lane e.stackAligned 24 (by decide)) rfl
  rw [saved.linkWord] at closed
  exact ⟨closed, h.2⟩

theorem epilogue {p : Placement} {s f : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s f) (saved : Saved p f input out sp link)
    (image : ImageMapped (p.view f) base)
    (pc : f.regs.get? .PC = some (sequential base 9))
    (spAt : f.regs.get? .x2 = some (privateStack sp)) (zero : f.regs.get? .x10 = some 0#64) :
    ∃ a b final, ClosedStep p base input out sp 10 f a ∧ ClosedStep p base input out sp 11 a b ∧ ClosedStep p base input out sp 12 b final ∧
      Stable p s final ∧ final.mem = f.mem ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x1 = some link ∧ final.regs.get? .x2 = some sp ∧ final.regs.get? .x10 = some 0#64 := by
  let a := advanceReg base 10 f .x1 link
  let b := advanceReg base 11 a .x2 (privateStack sp + 32#64)
  let final := put (put (prepare base 12 b) .nextPC link) .PC link
  obtain ⟨t10, sa⟩ := reload_link e stable saved spAt image (pc.trans (congrArg some (next_site base 9)))
  have pa : a.regs.get? .PC = some (sitePC base 11) :=
    (advanceReg_pc base 10 f .x1 link).trans (congrArg some (next_site base 10))
  have asp : a.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 10 f .x1 .x2 link (by decide) (by decide) (by decide)).trans spAt
  have t11 := e.leave_closed sa image pa asp
  have sb : Stable p s b := (((sa.prepare base 11).put .x2 _ rfl).put .PC _ rfl)
  have pb : b.regs.get? .PC = some (sitePC base 12) :=
    (advanceReg_pc base 11 a .x2 _).trans (congrArg some (next_site base 11))
  have blr : b.regs.get? .x1 = some link :=
    (advanceReg_keep base 11 a .x2 .x1 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 10 f .x1 link (by decide))
  have t12 := e.return_closed sb image pb blr
  have done : Stable p s final := (((sb.prepare base 12).put .nextPC _ rfl).put .PC _ rfl)
  have preserved (r : Register) (npc : r ≠ .PC) (nnext : r ≠ .nextPC) :
      final.regs.get? r = b.regs.get? r := by
    show (put (put (prepare base 12 b) .nextPC link) .PC link).regs.get? r = _
    rw [read_put_other _ _ _ _ npc, read_put_other _ _ _ _ nnext, prepare, read_put_other _ _ _ _ nnext]
  have stackFinal : final.regs.get? .x2 = some sp := by
    rw [preserved .x2 (by decide) (by decide), advanceReg_value base 11 a .x2 _ (by decide)]
    simp [privateStack, BitVec.add_assoc]
  have zeroFinal : final.regs.get? .x10 = some 0#64 :=
    (preserved .x10 (by decide) (by decide)).trans
      ((advanceReg_keep base 11 a .x2 .x10 _ (by decide) (by decide) (by decide)).trans
        ((advanceReg_keep base 10 f .x1 .x10 link (by decide) (by decide) (by decide)).trans zero))
  exact ⟨a, b, final, t10, t11, t12, done, rfl, read_put _ _ _,
    (preserved .x1 (by decide) (by decide)).trans blr, stackFinal, zeroFinal⟩

def secondRecord (out : Address) : Region := ⟨out + 24#64, 24⟩

omit placement in
private theorem second_base (out : Address) (valid : (outputRegion out).Valid) :
    (out + 24#64).toNat = out.toNat + 24 := by
  have h : out.toNat + 48 ≤ 2^64 := valid
  rw [BitVec.toNat_add]
  change (out.toNat + 24) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

omit placement in
private theorem second_subset {out : Address} (valid : (outputRegion out).Valid) (a : Address)
    (inside : (secondRecord out).Contains a) : (outputRegion out).Contains a := by
  change (out + 24#64).toNat ≤ a.toNat ∧ a.toNat < (out + 24#64).toNat + 24 at inside
  rw [second_base out valid] at inside
  change out.toNat ≤ a.toNat ∧ a.toNat < out.toNat + 48
  omega

omit placement in
private theorem second_loan {out : Address} (valid : (outputRegion out).Valid) :
    Span (secondRecord out) (out + 24#64) 24 := by
  have h : (secondRecord out).Valid := by
    change (out + 24#64).toNat + 24 ≤ 2^64
    rw [second_base out valid]
    exact valid
  simpa only [secondRecord, BitVec.add_zero] using inside_region h (offset := 0) (width := 24)
    (by change 0 + 24 ≤ 24; decide)

private theorem earlier_byte {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (i : Nat) (hi : i < 24) :
    ∀ b, (secondRecord out).Contains b → p.physical b ≠ p.physical (out + BitVec.ofNat 64 i) := by
  intro b belongs clash
  have a := region_contains_offset (outputRegion out) e.outputValid i (by change i < 48; omega)
  have equal : b = out + BitVec.ofNat 64 i :=
    e.boundary.noOutputAlias b _ (second_subset e.outputValid b belongs) a clash
  have h : out.toNat + 48 ≤ 2^64 := e.outputValid
  have before : (out + BitVec.ofNat 64 i).toNat = out.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : out.toNat + i < 2^64)]
  change (out + 24#64).toNat ≤ b.toNat ∧ _ at belongs
  rw [equal, before, second_base out e.outputValid] at belongs
  omega

omit placement in
private theorem keep_first_record {p : Placement} {call first second : Machine}
    {input out : Address}
    (output : VarintPut.RISCV64.outputBytes p call first input out)
    (keep : ∀ i < 24, (p.view second).byteAt (out + BitVec.ofNat 64 i) =
      (p.view first).byteAt (out + BitVec.ofNat 64 i)) :
    VarintPut.RISCV64.outputBytes p call second input out := by
  constructor
  · intro i hi
    exact (keep i (by omega)).trans (output.1 i hi)
  · intro i hi
    have same := keep (8 + i) (by omega)
    rw [← address_offset out 8 i] at same
    exact same.trans (output.2 i hi)

omit placement in
private theorem mapped_memory {p : Placement} {s t : Machine} (mem : s.mem = t.mem) :
    p.view s = p.view t := by
  unfold Placement.view
  rw [mem]

private theorem input_unchanged {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (frame : Outside p s t [stackRegion sp, outputRegion out])
    (offset : Nat) (fit : offset + 8 ≤ 16) :
    mappedBytes (p.view t) (input + BitVec.ofNat 64 offset) 8 =
      mappedBytes (p.view s) (input + BitVec.ofNat 64 offset) 8 := by
  apply frame.word_agree
  intro i hi r membership
  have loan : Span (inputRegion input) (input + BitVec.ofNat 64 offset) 8 := inside_region e.inputValid fit
  have loc := loan i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl <;> rintro ⟨b, member, eq⟩
  · exact e.stackInput b member _ loc eq
  · exact e.inputOutput _ loc b member eq.symm

omit placement in
private theorem Outside.addLoan {p : Placement} {s t : Machine} {loans : List Region}
    (f : Outside p s t loans) (r : Region) :
    Outside p s t (loans ++ [r]) :=
  fun a h => f a (fun k hk => h k (List.mem_append_left _ hk))

open Libp2p.VarintLength.RISCV64 (Site)

inductive Event where
  | wrapper (address : Address) (site : Site)
  | writer (address : Address) (site : VarintPut.RISCV64.Site)

abbrev Trace := List Event

inductive Invocation (p : Placement) (base : Address) : Machine → Trace → Machine → Prop where
  | done (s : Machine) : Invocation p base s [] s
  | localStep {s after final : Machine} {i : Fin 13} {trace : Trace} :
      fetchedStep base i s after → Invocation p base after trace final →
      Invocation p base s (.wrapper (sitePC base i) (siteAt i) :: trace) final
  | writerStep {s after final : Machine} {input out target : Address} {trace : Trace} :
      VarintPut.RISCV64.Run p s after (writer base) input out target →
      Invocation p base after trace final →
      Invocation p base s
        (((VarintPut.RISCV64.trace p s input).map
          (fun i => .writer (writer base + BitVec.ofNat 64 i.offset) i)) ++ trace) final

open VarintPut.RISCV64 (applyPeerWrites applyPeerWrites_append)

inductive Step (base : Address) : Machine → Event → Machine → Prop where
  | wrapper {s t : Machine} {i : Fin 13} (step : fetchedStep base i s t) :
      Step base s (.wrapper (sitePC base i) (siteAt i)) t
  | writer {s t : Machine} {i : VarintPut.RISCV64.Site}
      (step : VarintPut.RISCV64.Replay (writer base) s [i] t) :
      Step base s (.writer (writer base + BitVec.ofNat 64 i.offset) i) t

def Event.pc : Event → Address
  | .wrapper pc _ | .writer pc _ => pc

theorem Step.pc {base : Address} {s t : Machine} {e : Event} (step : Step base s e t) :
    s.regs.get? .PC = some e.pc := by
  cases step with
  | wrapper edge => exact edge.1
  | writer edge =>
    cases edge with
    | next s listed pc _ _ _ _ => exact pc

theorem Step.beforeReturn {p : Placement} {initial s t : Machine} {base input out sp link : Address}
    {e : Event} (entry : Entry p initial base input out sp link) (step : Step base s e t) :
    s.regs.get? .PC ≠ some link := by
  rw [step.pc]
  intro hit
  have same := Option.some.inj hit
  cases step with
  | wrapper _ => exact entry.targetOutsideWrapper _ same
  | writer edge =>
    cases edge with
    | next _ listed _ _ _ _ _ => exact entry.targetOutsideWriter _ listed same

inductive ClosedInvocation (p : Placement) (base input out sp : Address) :
    Machine → Trace → Machine → Prop where
  | done (s : Machine) : ClosedInvocation p base input out sp s [] s
  | next {s t u : Machine} {event : Event} {tail : Trace}
      (step : ∀ writes, SafeWrites p base input out sp writes →
        Step base (applyPeerWrites s writes) event (applyPeerWrites t writes))
      (rest : ClosedInvocation p base input out sp t tail u) :
      ClosedInvocation p base input out sp s (event :: tail) u

theorem ClosedInvocation.wrap {p : Placement} {base input out sp : Address}
    {s t u : Machine} {i : Fin 13} {tail : Trace}
    (step : ClosedStep p base input out sp i s t)
    (rest : ClosedInvocation p base input out sp t tail u) :
    ClosedInvocation p base input out sp s (.wrapper (sitePC base i) (siteAt i) :: tail) u :=
  .next (fun writes safe => .wrapper (step writes safe)) rest

theorem ClosedInvocation.link {p : Placement} {base input out sp a b : Address}
    {s t u : Machine} {sites : List VarintPut.RISCV64.Site} {tail : Trace}
    (code : (writerRegion base).Valid)
    (inLoan : Span (inputRegion input) a 8) (outLoan : Span (outputRegion out) b 24)
    (called : VarintPut.RISCV64.ClosedReplay (writer base)
      (VarintPut.RISCV64.PeerSafe p (writer base) a b) s sites t)
    (rest : ClosedInvocation p base input out sp t tail u) :
    ClosedInvocation p base input out sp s
      (sites.map (fun i => .writer (writer base + BitVec.ofNat 64 i.offset) i) ++ tail) u := by
  induction called with
  | done _ => exact rest
  | next step _ ih =>
    refine .next (fun writes safe => .writer (step writes ?_)) (ih rest)
    intro w h
    exact (safe w h).forWriter code inLoan outLoan

theorem SafeWrites.append {p : Placement} {base input out sp : Address} {a b : List Peer}
    (first : SafeWrites p base input out sp a) (second : SafeWrites p base input out sp b) :
    SafeWrites p base input out sp (a ++ b) := by
  intro w member
  exact (List.mem_append.mp member).elim (first w) (second w)

inductive Scheduled (p : Placement) (base input out sp : Address) :
    Machine → Trace → Machine → Prop where
  | done (s : Machine) : Scheduled p base input out sp s [] s
  | cpu {s t u : Machine} {event : Event} {tail : Trace}
      (step : Step base s event t) (rest : Scheduled p base input out sp t tail u) :
      Scheduled p base input out sp s (event :: tail) u
  | peer {s t : Machine} {event : Event} {tail : Trace} (write : Peer)
      (safe : PeerSafe p base input out sp write.1)
      (rest : Scheduled p base input out sp (VarintPut.RISCV64.patchByte s write.1 write.2) (event :: tail) t) :
      Scheduled p base input out sp s (event :: tail) t

inductive ScheduledFirstReturn (p : Placement) (base input out sp link : Address) :
    Machine → Trace → Machine → Prop where
  | done (s : Machine) (ret : s.regs.get? .PC = some link) :
      ScheduledFirstReturn p base input out sp link s [] s
  | cpu {s t u : Machine} {event : Event} {tail : Trace}
      (beforeReturn : s.regs.get? .PC ≠ some link)
      (step : Step base s event t) (rest : ScheduledFirstReturn p base input out sp link t tail u) :
      ScheduledFirstReturn p base input out sp link s (event :: tail) u
  | peer {s t : Machine} {trace : Trace} (write : Peer) (beforeReturn : s.regs.get? .PC ≠ some link)
      (safe : PeerSafe p base input out sp write.1)
      (rest : ScheduledFirstReturn p base input out sp link
        (VarintPut.RISCV64.patchByte s write.1 write.2) trace t) :
      ScheduledFirstReturn p base input out sp link s trace t

theorem Scheduled.firstReturn {p : Placement} {initial s t : Machine} {base input out sp link : Address}
    {events : Trace} (entry : Entry p initial base input out sp link)
    (run : Scheduled p base input out sp s events t) (ret : t.regs.get? .PC = some link) :
    ScheduledFirstReturn p base input out sp link s events t := by
  induction run with
  | done s => exact .done s ret
  | cpu step _ ih => exact .cpu (step.beforeReturn entry) step (ih ret)
  | @peer middle _ _ _ write safe _ ih =>
    have live : middle.regs.get? .PC ≠ some link := by
      change (VarintPut.RISCV64.patchByte middle write.1 write.2).regs.get? .PC ≠ some link
      cases ih ret with
      | cpu never _ _ => exact never
      | peer _ never _ _ => exact never
    exact .peer write live safe (ih ret)

theorem Scheduled.prepend {p : Placement} {base input out sp : Address}
    {s t : Machine} {event : Event} {tail : Trace} (writes : List Peer)
    (safe : SafeWrites p base input out sp writes)
    (run : Scheduled p base input out sp (applyPeerWrites s writes) (event :: tail) t) :
    Scheduled p base input out sp s (event :: tail) t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    exact .peer w (safe w (by simp)) (ih (fun v h => safe v (by simp [h])) run)

theorem ClosedInvocation.schedule {p : Placement} {base input out sp : Address}
    {s t : Machine} {trace : Trace} (run : ClosedInvocation p base input out sp s trace t)
    (prefixWrites : List Peer) (prefixSafe : SafeWrites p base input out sp prefixWrites)
    (slots : List (List Peer)) (size : slots.length = trace.length)
    (safe : SafeWrites p base input out sp slots.flatten) :
    Scheduled p base input out sp (applyPeerWrites s prefixWrites) trace
      (applyPeerWrites t (prefixWrites ++ slots.flatten)) := by
  induction run generalizing prefixWrites slots with
  | done s =>
    cases slots with
    | nil => simpa only [List.flatten_nil, List.append_nil] using
        (Scheduled.done (p := p) (base := base) (input := input) (out := out) (sp := sp)
          (applyPeerWrites s prefixWrites))
    | cons w rest => simp at size
  | next step rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have sizeLater : later.length = _ := Nat.succ.inj size
      have firstSafe : SafeWrites p base input out sp first :=
        fun w h => safe w (by simp [h])
      have laterSafe : SafeWrites p base input out sp later.flatten :=
        fun w h => safe w (by simp [h])
      have both := prefixSafe.append firstSafe
      have cpu := Scheduled.cpu (step (prefixWrites ++ first) both)
        (ih (prefixWrites ++ first) both later sizeLater laterSafe)
      have moved := Scheduled.prepend (s := applyPeerWrites _ prefixWrites) first firstSafe (by
        simpa only [← applyPeerWrites_append] using cpu)
      simpa only [List.flatten_cons, List.append_assoc] using moved

/-- The linked wrapper's instruction trace depends on placement and the two public words. -/
def publicTrace (base first second : Address) : Trace :=
  let wrapped := fun i : Fin 13 => Event.wrapper (sitePC base i) (siteAt i)
  let called := fun value => (VarintPut.RISCV64.callTrace value).map
    (fun i => Event.writer (writer base + BitVec.ofNat 64 i.offset) i)
  [wrapped 0, wrapped 1, wrapped 2, wrapped 3, wrapped 4] ++ called first ++
  [wrapped 5, wrapped 6, wrapped 7, wrapped 8, wrapped 9] ++ called second ++
  [wrapped 10, wrapped 11, wrapped 12]

theorem traced_execution {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    ∃ final trace,
      Invocation p base s trace final ∧
      ClosedInvocation p base input out sp s trace final ∧
      trace = publicTrace base (mappedBytes (p.view s) input 8)
        (mappedBytes (p.view s) (input + 8#64) 8) ∧
      trace.length ≤ 147 ∧ Stable p s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x1 = some link ∧ final.regs.get? .x2 = some sp ∧
      final.regs.get? .x10 = some 0#64 ∧
      VarintPut.RISCV64.outputBytes p s final input out ∧
      VarintPut.RISCV64.outputBytes p s final (input + 8#64) (out + 24#64) ∧
      Outside p s final [stackRegion sp, outputRegion out] := by
  obtain ⟨a, b, c, d, call1, t0, t1, t2, t3, t4, stable1, image1, saved1, atSp1, proFrame, writer1⟩ :=
    prologue e
  obtain ⟨r1, run1, bytes1, frame1, pc1, _, bound1⟩ :=
    Writer.call p call1 (writer base) input out (sequential base 4) _ _ writer1
  have fixed1 := stable1.trans (Stable.fromWriter frame1.stable)
  have remain1 := saved1.afterWriter e.stackOutput e.stackValid frame1
  have sp1 : r1.regs.get? .x2 = some (privateStack sp) :=
    (frame1.stable.1.registers .x2 rfl).trans atSp1
  have code1 := e.wrapper_afterWriter image1 frame1
  have writerCode1 := VarintPut.RISCV64.Frame.image_preserved writer1.boundary frame1 writer1.loaded
  obtain ⟨f, g, h, j, call2, t5, t6, t7, t8, t9, stable2, mem2, atSp2, writer2⟩ :=
    second_setup e fixed1 remain1 code1 writerCode1 pc1 sp1
  have narrow := restrict_writer_output writer2 (second_subset e.outputValid) (second_loan e.outputValid)
  obtain ⟨r2, run2, bytes2, smallFrame, pc2, zero2, bound2⟩ :=
    Writer.call p call2 (writer base) (input + 8#64) (out + 24#64) (sequential base 9) _ _ narrow
  have frame2 := widen_writer_frame smallFrame (second_subset e.outputValid)
  have fixed2 := stable2.trans (Stable.fromWriter frame2.stable)
  have atR2 : r2.regs.get? .x2 = some (privateStack sp) :=
    (frame2.stable.1.registers .x2 rfl).trans atSp2
  have agree2 := mapped_memory (p := p) mem2
  have preserve2 : Saved p call2 input out sp link := by
    constructor
    · rw [agree2]; exact remain1.inputWord
    · rw [agree2]; exact remain1.outputWord
    · rw [agree2]; exact remain1.linkWord
  have remain2 := preserve2.afterWriter e.stackOutput e.stackValid frame2
  have code2 := e.wrapper_afterWriter (by rw [agree2]; exact code1) frame2
  obtain ⟨k, l, final, t10, t11, t12, fixed, memFinal, ret, ra, stack, zero⟩ :=
    epilogue e fixed2 remain2 code2 pc2 atR2 zero2
  have writerClosed1 := Writer.call_closed writer1 run1
  have writerClosed2 := Writer.call_closed narrow run2
  have inputLoan1 : Span (inputRegion input) input 8 := by
    simpa only [BitVec.add_zero] using
      inside_region e.inputValid (offset := 0) (width := 8) (by change 0 + 8 ≤ 16; decide)
  have outputLoan1 : Span (outputRegion out) out 24 := writer1.outputLoan
  have inputLoan2 : Span (inputRegion input) (input + 8#64) 8 :=
    inside_region e.inputValid (offset := 8) (width := 8) (by change 8 + 8 ≤ 16; decide)
  let finishClosed := ClosedInvocation.wrap t10
    (ClosedInvocation.wrap t11 (ClosedInvocation.wrap t12 (.done _)))
  let writeClosed2 := ClosedInvocation.link e.writerValid inputLoan2 writer2.outputLoan
    writerClosed2 finishClosed
  let middleClosed := ClosedInvocation.wrap t5 (ClosedInvocation.wrap t6
    (ClosedInvocation.wrap t7 (ClosedInvocation.wrap t8 (ClosedInvocation.wrap t9 writeClosed2))))
  let writeClosed1 := ClosedInvocation.link e.writerValid inputLoan1 outputLoan1
    writerClosed1 middleClosed
  let startClosed := ClosedInvocation.wrap t0 (ClosedInvocation.wrap t1
    (ClosedInvocation.wrap t2 (ClosedInvocation.wrap t3 (ClosedInvocation.wrap t4 writeClosed1))))
  let finishing := Invocation.localStep (p := p) (t10 [] (by simp [SafeWrites])) (Invocation.localStep (t11 [] (by simp [SafeWrites])) (Invocation.localStep (t12 [] (by simp [SafeWrites])) (.done _)))
  let write2 := Invocation.writerStep run2 finishing
  let middle := Invocation.localStep (t5 [] (by simp [SafeWrites])) (Invocation.localStep (t6 [] (by simp [SafeWrites]))
    (Invocation.localStep (t7 [] (by simp [SafeWrites])) (Invocation.localStep (t8 [] (by simp [SafeWrites])) (Invocation.localStep (t9 [] (by simp [SafeWrites])) write2))))
  let write1 := Invocation.writerStep run1 middle
  let start := Invocation.localStep (t0 [] (by simp [SafeWrites])) (Invocation.localStep (t1 [] (by simp [SafeWrites]))
    (Invocation.localStep (t2 [] (by simp [SafeWrites])) (Invocation.localStep (t3 [] (by simp [SafeWrites])) (Invocation.localStep (t4 [] (by simp [SafeWrites])) write1))))
  have frameCall1 := proFrame.addLoan (outputRegion out)
  have frameCall2 := frameCall1.trans
    ((Outside.ofWriter frame1 (List.mem_cons_of_mem _ List.mem_cons_self)).trans (Outside.same mem2))
  have frameFinal := frameCall2.trans
    ((Outside.ofWriter frame2 (List.mem_cons_of_mem _ List.mem_cons_self)).trans (Outside.same memFinal))
  have firstVal : mappedBytes (p.view call1) input 8 = mappedBytes (p.view s) input 8 := by
    simpa only [BitVec.add_zero] using input_unchanged e frameCall1 0 (by decide)
  have secondVal : mappedBytes (p.view call2) (input + 8#64) 8 = mappedBytes (p.view s) (input + 8#64) 8 :=
    input_unchanged e frameCall2 8 (by decide)
  have agreeFinal := mapped_memory (p := p) memFinal
  have first : VarintPut.RISCV64.outputBytes p call1 final input out := by
    apply keep_first_record bytes1
    intro i hi
    rw [agreeFinal, smallFrame.view_outside]
    · rw [agree2]
    · exact earlier_byte e i hi
  have out1 : VarintPut.RISCV64.outputBytes p s final input out := by
    unfold VarintPut.RISCV64.outputBytes VarintPut.RISCV64.bytes at first ⊢
    rw [firstVal] at first
    exact first
  have out2 : VarintPut.RISCV64.outputBytes p s final (input + 8#64) (out + 24#64) := by
    unfold VarintPut.RISCV64.outputBytes VarintPut.RISCV64.bytes at bytes2 ⊢
    rw [secondVal] at bytes2
    rw [agreeFinal]
    exact bytes2
  refine ⟨final, _, start, startClosed, ?_, ?_, fixed, ret, ra, stack, zero, out1, out2, frameFinal⟩
  · unfold publicTrace VarintPut.RISCV64.trace
    rw [firstVal, secondVal]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega

omit placement in
theorem Outside.peers {p : Placement} {s t : Machine} {loans : List Region}
    (frame : Outside p s t loans) (writes : List Peer) :
    Outside p (applyPeerWrites s writes) (applyPeerWrites t writes) loans := by
  induction writes generalizing s t with
  | nil => exact frame
  | cons w rest ih =>
    apply ih
    intro a apart
    simp only [VarintPut.RISCV64.patchByte, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact frame a apart

theorem SafeWrites.byte {p : Placement} {base input out sp : Address}
    {writes : List Peer} (safe : SafeWrites p base input out sp writes) (s : Machine)
    {a : Address} (loan : (outputRegion out).Contains a) :
    (p.view (applyPeerWrites s writes)).byteAt a = (p.view s).byteAt a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (p.view (applyPeerWrites (VarintPut.RISCV64.patchByte s w.1 w.2) rest)).byteAt _ = _
    rw [ih (fun v h => safe v (by simp [h]))]
    exact VarintPut.RISCV64.view_patch_peer p s w.1 a w.2
      ((safe w (by simp)).2 (outputRegion out) (by simp) a loan)

theorem SafeWrites.output {p : Placement} {base input out sp inPtr outPtr : Address}
    {writes : List Peer} (safe : SafeWrites p base input out sp writes)
    {s t : Machine} (loan : Span (outputRegion out) outPtr 24)
    (data : VarintPut.RISCV64.outputBytes p s t inPtr outPtr) :
    VarintPut.RISCV64.outputBytes p s (applyPeerWrites t writes) inPtr outPtr := by
  constructor
  · intro i hi
    rw [safe.byte t (loan i (by omega))]
    exact data.1 i hi
  · intro i hi
    have inside := loan (8 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    rw [safe.byte t inside]
    exact data.2 i hi

theorem scheduled_execution {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    ∃ final trace, trace = publicTrace base (mappedBytes (p.view s) input 8)
        (mappedBytes (p.view s) (input + 8#64) 8) ∧ trace.length ≤ 147 ∧
      ∀ slots : List (List Peer), slots.length = trace.length →
        SafeWrites p base input out sp slots.flatten →
        let scheduled := applyPeerWrites final slots.flatten
        ScheduledFirstReturn p base input out sp link s trace scheduled ∧
        Stable p s scheduled ∧ scheduled.regs.get? .PC = some link ∧
        scheduled.regs.get? .x1 = some link ∧ scheduled.regs.get? .x2 = some sp ∧
        scheduled.regs.get? .x10 = some 0#64 ∧
        VarintPut.RISCV64.outputBytes p s scheduled input out ∧
        VarintPut.RISCV64.outputBytes p s scheduled (input + 8#64) (out + 24#64) ∧
        Outside p (applyPeerWrites s slots.flatten) scheduled [stackRegion sp, outputRegion out] := by
  obtain ⟨final, trace, _, closed, publicly, bound, stable, ret, ra, stack, zero, first, second, outside⟩ :=
    traced_execution e
  refine ⟨final, trace, publicly, bound, ?_⟩
  intro slots size safe
  have schedule := closed.schedule [] (by simp [SafeWrites]) slots size safe
  have registers := VarintPut.RISCV64.applyPeerWrites_regs final slots.flatten
  have firstLoan : Span (outputRegion out) out 24 := by
    simpa only [BitVec.add_zero] using
      inside_region e.outputValid (offset := 0) (width := 24) (by change 0 + 24 ≤ 48; decide)
  have secondLoan : Span (outputRegion out) (out + 24#64) 24 :=
    inside_region e.outputValid (offset := 24) (width := 24) (by change 24 + 24 ≤ 48; decide)
  have reached : (applyPeerWrites final slots.flatten).regs.get? .PC = some link := by
    rw [registers]
    exact ret
  have exactSchedule : Scheduled p base input out sp s trace
      (applyPeerWrites final slots.flatten) := by simpa only [List.nil_append] using schedule
  exact ⟨exactSchedule.firstReturn e reached, safe.stable stable,
    by rw [registers]; exact ret, by rw [registers]; exact ra, by rw [registers]; exact stack,
    by rw [registers]; exact zero, safe.output firstLoan first, safe.output secondLoan second,
    outside.peers _⟩

end Libp2p.MplexHeader.RISCV64
