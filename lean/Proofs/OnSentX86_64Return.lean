import Proofs.OnSentX86_64Call
import Proofs.QCloseX86_64ReturnSteps

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def lookupOffset (s : Cpu) (g : Conn.Geometry) : Nat :=
  Conn.lookup g (wordsAt s) (request s g).event.connection

theorem lookupOffset_bound {s : Cpu} {extent : Nat} {g : Conn.Geometry}
    (valid : Conn.Valid extent g) : lookupOffset s g < 2^64 := by
  unfold lookupOffset Conn.lookup
  dsimp only
  split <;> rename_i hi
  · split
    · have bound := valid.inState
      have fits := valid.extentFits
      unfold Conn.stride at *
      omega
    · decide
  · decide

theorem lift_lookup {base : Val} {s t : Cpu} {es : List Event}
    (ran : Conn.X86_64.Retires (conn base) es s t) : Retires base es s t := by
  induction ran with
  | done s => exact .done s
  | next edge _ later => exact .next (.callee edge) later

theorem Retires.append {base : Val} {s t u : Cpu} {a b : List Event}
    (front : Retires base a s t) (back : Retires base b t u) : Retires base (a ++ b) s u := by
  induction front with
  | done => exact back
  | next edge _ later => exact .next edge (later back)

theorem returnedAgree {base : Val} {s : Cpu} {g : Conn.Geometry}
    {p : Val} {n : Nat}
    (frame : Disjoint p n (Conn.X86_64.privateStack (calleeEntryState base s)) 72)
    (out : Disjoint p n (stackWord s 48) 8) :
    Agree (Conn.X86_64.returnMemory (conn base) (calleeEntryState base s) g)
      (spills base s) p n :=
  Conn.X86_64.return_agree frame out

structure ReturnedLookup (base : Val) (s t : Cpu) (g : Conn.Geometry) : Prop where
  ran : Retires base (setupTrace base s ++ Conn.X86_64.trace (conn base) (calleeEntryState base s) g) s t
  pc : t.rip = site base 6
  sp : t.regs.rsp = frame s
  live : t.ms = none
  mem : t.mem = Conn.X86_64.returnMemory (conn base) (calleeEntryState base s) g
  slot : t.mem.readSize .q (stackWord s 48) = BitVec.ofNat 64 (lookupOffset s g)
  root : t.mem.readSize .q (stackWord s 32) = s.regs.rdi
  input : t.mem.readSize .q (stackWord s 40) = s.regs.rsi
  caller : t.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  image : HasImage base t.mem
  kept : Conn.X86_64.Kept (calleeEntryState base s) t

theorem invoke_lookup {base : Val} {s : Cpu} {g : Conn.Geometry} {extent : Nat}
    (e : Entry base s extent g) : ∃ t, ReturnedLookup base s t g := by
  let entry := checked_entry e
  let t := Conn.X86_64.finalState (calleeEntryState base s) g
  obtain ⟨ran, pc, sp, live, _, mem⟩ := Conn.X86_64.serial entry
  refine ⟨t, (prefix_run e).append (lift_lookup ran), pc.trans (savedResume base s), ?_,
    live, mem, ?_, ?_, ?_, ?_, ?_, Conn.X86_64.callable_kept entry⟩
  · change (Conn.X86_64.finalState (calleeEntryState base s) g).regs.rsp = _
    rw [sp]
    change s.regs.rsp - 64#64 + 8#64 = s.regs.rsp - 56#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · change (Conn.X86_64.finalState (calleeEntryState base s) g).mem.readSize .q
      (stackWord s 48) = _
    rw [mem]
    exact (readSize_writeSize_q _ _ _).trans (result_matches e)
  · rw [show t.mem = _ from mem]
    have frame : Disjoint (stackWord s 32) 8 (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
      rw [word_address]
      exact savedNotLookup base s (by decide) (by decide)
    have out : Disjoint (stackWord s 32) 8 (stackWord s 48) 8 := by
      rw [word_address, word_address]
      exact stack_disjoint s (by decide) (by decide) (.inl (by decide))
    exact (returnedAgree frame out).readWord.trans (storedRoot base s)
  · rw [show t.mem = _ from mem]
    have frame : Disjoint (stackWord s 40) 8 (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
      rw [word_address]
      exact savedNotLookup base s (by decide) (by decide)
    have out : Disjoint (stackWord s 40) 8 (stackWord s 48) 8 := by
      rw [word_address, word_address]
      exact stack_disjoint s (by decide) (by decide) (.inl (by decide))
    exact (returnedAgree frame out).readWord.trans (storedInput base s)
  · rw [show t.mem = _ from mem]
    have frame : Disjoint s.regs.rsp 8 (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
      rw [stack_initial s]
      exact savedNotLookup base s (by decide) (by decide)
    have out : Disjoint s.regs.rsp 8 (stackWord s 48) 8 := by
      rw [word_address, stack_initial s]
      exact stack_disjoint s (by decide) (by decide) (.inr (by decide))
    exact (returnedAgree frame out).readWord.trans (storedCaller base s)
  · rw [show t.mem = _ from mem]
    apply image_agree _ e.wrapper
    have frame : Disjoint base image.length (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
      rw [lookupStack]
      exact fun p here h => e.wrapperFrame p here (narrowStack s h)
    have out : Disjoint base image.length (stackWord s 48) 8 :=
      fun p here h => e.wrapperFrame p here (wordInStack s (by decide) h)
    exact fun p here => (returnedAgree frame out p here).trans (spills_agree base s e.wrapperFrame p here)

def select (t : Cpu) : Cpu :=
  step instructions[8]! (step instructions[7]! (step instructions[6]! t))

theorem decision {base : Val} {s t : Cpu} {g : Conn.Geometry} {extent : Nat}
    (e : Entry base s extent g) (lookup : ReturnedLookup base s t g) :
    Retires base [(site base 6, [(false, stackWord s 48, 8)]),
      (site base 7, []), (site base 8, [])] t (select t) ∧
    (select t).rip = (if lookupOffset s g = 0 then site base 19 else site base 9) ∧
    (select t).ms = none ∧ (select t).mem = t.mem ∧
    (select t).regs.rsp = frame s ∧
    (select t).regs.rax = BitVec.ofNat 64 (lookupOffset s g) := by
  let a := step instructions[6]! t
  have aa : a.regs = t.regs.set .rax (t.mem.readSize .q (t.regs.rsp + 48#64)) ∧
      a.mem = t.mem ∧ a.rip = t.rip + 5#64 ∧ a.ms = none :=
    QClose.X86_64.load_word t lookup.live .rax .rsp 48 5
  have aPC : a.rip = site base 7 := by
    rw [aa.2.2.1, lookup.pc]
    simp [site, offsets, BitVec.add_assoc]
  have aRAX : a.regs.rax = BitVec.ofNat 64 (lookupOffset s g) := by
    rw [aa.1]
    change t.mem.readSize .q (t.regs.rsp + 48#64) = _
    rw [lookup.sp]
    exact lookup.slot
  have aSP : a.regs.rsp = frame s := by rw [aa.1]; exact lookup.sp
  have aImage : HasImage base a.mem := aa.2.1.symm ▸ lookup.image
  have edge6 : Step base t a (site base 6, [(false, stackWord s 48, 8)]) := by
    refine wrapper_step 6 lookup.image lookup.live lookup.pc rfl ?_
    rw [show instructions[(6 : Fin 22).val]! =
        (⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ : Instr) from rfl]
    simp [Conn.X86_64.observation, Slot.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, lookup.pc, lookup.sp, stackWord]
  let b := step instructions[7]! a
  have bb : b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none ∧ b.rip = a.rip + 3#64 ∧
      b.flags.zf = (a.regs.rax == 0) := by
    obtain ⟨regs, mem, live, pc, zf, _⟩ := QClose.X86_64.test_effect a aa.2.2.2
    exact ⟨regs, mem, live, pc, zf⟩
  have bPC : b.rip = site base 8 := by
    rw [bb.2.2.2.1, aPC]
    simp [site, offsets, BitVec.add_assoc]
  have zero : b.flags.zf = decide (lookupOffset s g = 0) := by
    rw [bb.2.2.2.2, aRAX]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lookupOffset_bound e.valid)]
  have edge7 : Step base a b (site base 7, []) := by
    refine wrapper_step 7 aImage aa.2.2.2 aPC rfl ?_
    change (a.rip, []) = _
    rw [aPC]
  have bImage : HasImage base b.mem := bb.2.1.symm ▸ aImage
  have branchTaken : b.rip + 2#64 + 42#64 = site base 19 := by
    rw [bPC]
    simp [site, offsets, BitVec.add_assoc]
  have branchNext : b.rip + 2#64 = site base 9 := by
    rw [bPC]
    simp [site, offsets, BitVec.add_assoc]
  have branchCanonical : canonical (b.rip + 2#64 + 42#64) = true := branchTaken.symm ▸ e.onSentMiss
  have edge8 : Step base b (select t) (site base 8, []) := by
    refine wrapper_step 8 bImage bb.2.2.1 bPC rfl ?_
    change (b.rip, []) = _
    rw [bPC]
  have picked : (select t).regs = b.regs ∧ (select t).mem = b.mem ∧
      (select t).ms = none ∧
      (select t).rip = (if lookupOffset s g = 0 then site base 19 else site base 9) := by
    change let c := step ⟨.jcc .e 42, 2⟩ b
      c.regs = b.regs ∧ c.mem = b.mem ∧ c.ms = none ∧ c.rip = _
    have jumpSite : site base 9 + 42#64 = site base 19 := by
      rw [← branchNext]
      exact branchTaken
    by_cases h : lookupOffset s g = 0 <;>
      simp [step, Cpu.stopped, Op.lockIllegal, bb.2.2.1, Cc.eval, zero, h,
        Cpu.setRipChecked, Cpu.setRip, branchCanonical, branchTaken, branchNext, jumpSite, e.onSentMiss]
  exact ⟨.next edge6 (.next edge7 (.next edge8 (.done _))), picked.2.2.2,
    picked.2.2.1, picked.2.1.trans (bb.2.1.trans aa.2.1),
    congrArg Regs.rsp (picked.1.trans bb.1) |>.trans aSP,
    congrArg Regs.rax (picked.1.trans bb.1) |>.trans aRAX⟩

end Libp2p.OnSent.X86_64
