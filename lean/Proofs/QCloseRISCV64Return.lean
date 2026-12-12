import Proofs.QCloseRISCV64Call

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem read7 (m : Machine) (v : Address) (known : m.regs.get? .x7 = some v) :
    (rX_bits (.Regidx 7)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 _ known] <;>
    exact run_read m .x7 _ known

private theorem permit_jump (s : Machine) (target : Address)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : Address) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, Sail.ConcurrencyInterfaceV1.PreSail.assert, SailME.run,
    Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map,
    QEvent.RISCV64.run_bind, QEvent.RISCV64.run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

theorem site_even {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 21)
    (offset : (siteAt i).offset % 2 = 0) : Sail.BitVec.access (sitePC c.base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  unfold sitePC
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), e.textEven, offset]

def redirect (c : Call) (i : Fin 21) (s : Machine) (pc : Address) : Machine :=
  put (put (prepare c.base i s) .nextPC pc) .PC pc

private theorem redirect_stable {c : Call} {p : Mapping} {s t : Machine} {i : Fin 21}
    (a : AtSite c p s t i) (target : Address) : Stable p s (redirect c i t target) :=
  ((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

private theorem redirect_reg {c : Call} {i : Fin 21} {s : Machine} {r : Register} (target : Address)
    (pg : r ≠ .PC) (ng : r ≠ .nextPC) :
    (redirect c i s target).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ pg).trans ((read_put_other _ _ _ _ ng).trans (prepare_read ng))

theorem ClosedStep.redirect {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    {i : Fin 21} (a : AtSite c p s t i) (target : Address)
    (obs : observed c i t = wrapperEvent c i)
    (effect : ∀ m, m.regs = (prepare c.base i t).regs → VarintLength.RISCV64.DecodeProfile m →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m =
        .ok (.Retire_Success ()) (put m .nextPC target)) :
    ClosedStep c p i t (redirect c i t target) := by
  refine ⟨obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base i u
  have stable := a.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := a.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using a.pc
  have decoded := e.profile m (stable.put .nextPC (sequential c.base i) rfl)
  have ran := (e.ready stable loaded i pc).retire (effect m (preparePeers _ _ _ _) decoded)
    target (read_put _ _ _)
  simpa only [redirect, u, m, prepare, put_peers] using ran

def branchSite (c : Call) : Fin 21 := if c.request.fits then 13 else 18

def fallThrough (c : Call) (i : Fin 21) (s : Machine) : Machine :=
  put (prepare c.base i s) .PC (sequential c.base i)

private theorem branch_effect (m : Machine) (left right : regidx) (disp : BitVec 13)
    (x y pc : Address) (atPC : m.regs.get? .PC = some pc)
    (readLeft : (rX_bits left).run m = .ok x m) (readRight : (rX_bits right).run m = .ok y m)
    (taken : (jump_to (pc + sign_extend (m := 64) disp)).run m =
      .ok (.Retire_Success ()) (put m .nextPC (pc + sign_extend (m := 64) disp))) :
    (execute_BTYPE disp right left .BNE).run m =
      .ok (.Retire_Success ()) (if x = y then m else put m .nextPC (pc + sign_extend (m := 64) disp)) := by
  by_cases equal : x = y <;>
    simp [execute_BTYPE, QEvent.RISCV64.run_bind, QEvent.RISCV64.run_pure, RETIRE_SUCCESS,
      run_read _ _ _ atPC, readLeft, readRight, taken, equal]

theorem fallBranch {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (a : AtSite c p s t 12) (zero : t.regs.get? .x10 = some (0#64)) :
    ClosedStep c p 12 t (fallThrough c 12 t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 12 u
  have stable := a.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := a.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 12) := by simpa only [u, applyPeerWrites_regs] using a.pc
  have same : m.regs = (prepare c.base 12 t).regs := preparePeers _ _ _ _
  have z10 : (rX_bits (.Regidx (10#5))).run m = .ok (0#64) m := read10 m _ (read_prepared (base := c.base) (i := 12) (s := t) same (by decide) zero)
  have z0 : (rX_bits (.Regidx (0#5))).run m = .ok (0#64) m := rfl
  have effect : (QEvent.RISCV64.executeScalar (siteAt 12).scalar).run m =
      .ok (.Retire_Success ()) m := by
    have atPC := read_prepared (base := c.base) (i := 12) (s := t) same (by decide) a.pc
    have destination : sitePC c.base 12 + sign_extend (m := 64) (14#13) = sitePC c.base 18 := by
      change c.base + 30#64 + 14#64 = c.base + 44#64
      rw [BitVec.add_assoc]; rfl
    have taken := permit_jump m (sitePC c.base 18) (site_even e 18 (by decide))
      (e.profile m (stable.put .nextPC (sequential c.base 12) rfl)).compressed
    change (execute_BTYPE (14#13) (.Regidx (0#5)) (.Regidx (10#5)) .BNE).run m = _
    exact (branch_effect _ _ _ _ _ _ _ atPC z10 z0 (by rw [destination]; exact taken)).trans
      (by rw [if_pos rfl])
  have step := (e.ready stable loaded 12 pc).retire effect _ (read_put _ _ _)
  simpa only [fallThrough, u, m, prepare, put_peers] using step

theorem jumpBranch {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (a : AtSite c p s t 12) (one : t.regs.get? .x10 = some (1#64)) :
    ClosedStep c p 12 t (redirect c 12 t (sitePC c.base 18)) := by
  apply ClosedStep.redirect e a _ rfl
  intro m same profile
  have atPC := read_prepared (base := c.base) (i := 12) (s := t) same (by decide) a.pc
  have v10 : (rX_bits (.Regidx (10#5))).run m = .ok (1#64) m := read10 m _ (read_prepared (base := c.base) (i := 12) (s := t) same (by decide) one)
  have v0 : (rX_bits (.Regidx (0#5))).run m = .ok (0#64) m := rfl
  have destination : sitePC c.base 12 + sign_extend (m := 64) (14#13) = sitePC c.base 18 := by
    change c.base + 30#64 + 14#64 = c.base + 44#64
    rw [BitVec.add_assoc]; rfl
  have allowed := permit_jump m (sitePC c.base 18)
    (site_even e 18 (by decide)) profile.compressed
  change (execute_BTYPE (14#13) (.Regidx (0#5)) (.Regidx (10#5)) .BNE).run m = _
  rw [branch_effect _ _ _ _ _ _ _ atPC v10 v0 (by rw [destination]; exact allowed),
    if_neg (by decide : (1#64) ≠ 0#64), destination]


theorem return_edge {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (a : AtSite c p s t 20) (link : t.regs.get? .x1 = some c.returnPC) :
    ClosedStep c p 20 t (redirect c 20 t c.returnPC) := by
  apply ClosedStep.redirect e a _ rfl
  intro m same profile
  have atRA := read_prepared (base := c.base) (i := 20) (s := t) same (by decide) link
  have next : m.regs.get? .nextPC = some (sequential c.base 20) :=
    (congrArg (fun f => f.get? .nextPC) same).trans (read_put _ _ _)
  exact VarintLength.RISCV64.execute_return m c.returnPC _ atRA next e.returnEven profile

private theorem end_queue_word {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (yes : c.request.fits) (value : Address) :
    mappedBytes (p.view (patchWord t (p.physical (c.queue ((reservation c.request).offset+16))) value))
      (c.slot 0) 8 = mappedBytes (p.view t) (c.slot 0) 8 := by
  have isRecord : c.recordWord (c.queue ((reservation c.request).offset+16)) := ⟨yes, .inr ⟨2, rfl⟩⟩
  apply e.unchanged (.inr isRecord)
  intro j hj k hk
  exact e.frameState _ (slotSpan e.frameValid 0 (by decide) j hj) _
    (recordSpan e.layout e.stateValid isRecord k hk)

theorem finish {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (atEnd : AtSite c p s t 18) (sp : t.regs.get? .x2 = some c.frameBase)
    (result : t.regs.get? .x10 = some (QClose.status c.request))
    (linkWord : mappedBytes (p.view t) (c.slot 0) 8 = c.returnPC) :
    ∃ u, ClosedRun c p t (([18, 19, 20] : List (Fin 21)).map (wrapperEvent c)) u ∧
      Stable p s u ∧ u.regs.get? .PC = some c.returnPC ∧
      u.regs.get? .x2 = some c.stack ∧ u.regs.get? .x1 = some c.returnPC ∧
      u.regs.get? .x10 = some (QClose.status c.request) ∧ u.mem = t.mem := by
  let f := advanceRegister c.base 18 t .x1 c.returnPC
  have effective : c.frameBase + (0#12).signExtend 64 = c.slot 0 := rfl
  have edge18 : ClosedStep c p 18 t f := by
    apply ClosedStep.load e atEnd.stable atEnd.loaded 18 atEnd.pc .x1 c.returnPC id (by decide)
      (.Regidx 2) (.Regidx 1) 0 rfl c.frameBase (c.slot 0) effective (slot_read c 0)
      (stack_slot c 0 (by decide) (frame_aligned e.stackAligned e.stackFits)) linkWord (slot_loan e 0)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 18) (s := t) same (by decide) sp)
    · intro m; rfl
    · change Observation.mk _ _ ((t.regs.get? .x2).map fun p => (false,p,8)) = _
      rw [sp]
      simp [wrapperEvent, Call.slot, BitVec.add_zero]
  have stage19 : AtSite c p s f 19 := atEnd.register .x1 c.returnPC rfl rfl
  have aftSP : f.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 18) (s := t) (r := .x1) (other := .x2)
      c.returnPC (by decide) (by decide) (by decide)).trans sp
  have link : f.regs.get? .x1 = some c.returnPC := updated _ (by decide)
  let g := advanceRegister c.base 19 f .x2 c.stack
  have edge19 : ClosedStep c p 19 f g := by
    apply ClosedStep.writeRegister e stage19.stable stage19.loaded 19 stage19.pc .x2 c.stack (by decide) rfl
    intro m same
    have effect := MplexHeader.RISCV64.execute_stack_adjust m c.frameBase (48#12)
      (read_prepared (base := c.base) (i := 19) (s := f) same (by decide) aftSP)
    have address : c.frameBase + (48#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
    exact effect.trans (congrArg (fun p => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 p)) address)
  have stage20 : AtSite c p s g 20 := stage19.register .x2 c.stack rfl rfl
  have restored : g.regs.get? .x1 = some c.returnPC :=
    (unchanged (base := c.base) (i := 19) (s := f) (r := .x2) (other := .x1)
      c.stack (by decide) (by decide) (by decide)).trans link
  have stack : g.regs.get? .x2 = some c.stack := updated _ (by decide)
  let u := redirect c 20 g c.returnPC
  have ret := return_edge e stage20 restored
  refine ⟨u, register_chain edge18 (register_chain edge19 (register_chain ret (.done u))),
    redirect_stable stage20 c.returnPC, read_put _ _ _, ?_, ?_, ?_, rfl⟩
  · exact (redirect_reg (c := c) (i := 20) (s := g) (r := .x2) c.returnPC (by decide) (by decide)).trans stack
  · exact (redirect_reg (c := c) (i := 20) (s := g) (r := .x1) c.returnPC (by decide) (by decide)).trans restored
  · exact (redirect_reg (c := c) (i := 20) (s := g) (r := .x10) c.returnPC (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 19) (s := f) (r := .x2) (other := .x10)
        c.stack (by decide) (by decide) (by decide)).trans
        ((unchanged (base := c.base) (i := 18) (s := t) (r := .x1) (other := .x10)
          c.returnPC (by decide) (by decide) (by decide)).trans result))

private theorem success_body {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (yes : c.request.fits) (initial : AtSite c p s t 13) (stack : t.regs.get? .x2 = some c.frameBase)
    (result : t.regs.get? .x10 = some (QClose.status c.request)) (memory : t.mem = (reserved c p s).mem) :
    ∃ u, ClosedRun c p t (([13,14,15,16,17] : List (Fin 21)).map (wrapperEvent c)) u ∧
      AtSite c p s u 18 ∧ u.regs.get? .x2 = some c.frameBase ∧
      u.regs.get? .x10 = some (QClose.status c.request) ∧
      u.mem = (QClose.RISCV64.result c p s).mem ∧
      mappedBytes (p.view u) (c.slot 0) 8 = c.returnPC := by
  let offset := BitVec.ofNat 64 (reservation c.request).offset
  have offsetWord : mappedBytes (p.view t) (c.slot 24) 8 = offset :=
    (word_mem memory).trans (loaded_offset e yes)
  have stateWord : mappedBytes (p.view t) (c.slot 32) 8 = c.events :=
    (word_mem memory).trans ((kept_spill e 4 (by decide)).trans (saved_state e))
  have connWord : mappedBytes (p.view t) (c.slot 40) 8 = c.request.connection :=
    (word_mem memory).trans ((kept_spill e 5 (by decide)).trans (saved_connection e))
  have linkWord : mappedBytes (p.view t) (c.slot 0) 8 = c.returnPC :=
    (word_mem memory).trans ((kept_spill e 0 (by decide)).trans (consumed_link e))
  have aligned := frame_aligned e.stackAligned e.stackFits
  have sp13 := stack
  have stage13 := initial
  have status13 := result
  let t14 := advanceRegister c.base 13 t .x5 (offset)
  have edge13 : ClosedStep c p 13 t t14 := by
    apply ClosedStep.load e stage13.stable stage13.loaded 13 stage13.pc .x5 (offset) id (by decide)
      (.Regidx 2) (.Regidx 5) 24 rfl c.frameBase (c.slot 24) rfl (slot_read c 3)
      (stack_slot c 24 (by decide) aligned) (offsetWord) (slot_loan e 3)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 13) (s := t) same (by decide) sp13)
    · intro m; rfl
    · change Observation.mk _ _ ((t.regs.get? .x2).map fun p => (false,p+24#64,8)) = _
      rw [sp13]; rfl
  have stage14 : AtSite c p s t14 14 := stage13.register .x5 (offset) rfl rfl
  have sp14 : t14.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 13) (s := t) (r := .x5) (other := .x2)
      (offset) (by decide) (by decide) (by decide)).trans sp13
  have status14 : t14.regs.get? .x10 = some (QClose.status c.request) :=
    (unchanged (base := c.base) (i := 13) (s := t) (r := .x5) (other := .x10)
      (offset) (by decide) (by decide) (by decide)).trans status13
  have off14 : t14.regs.get? .x5 = some (offset) := updated _ (by decide)
  let t15 := advanceRegister c.base 14 t14 .x6 (c.events)
  have edge14 : ClosedStep c p 14 t14 t15 := by
    apply ClosedStep.load e stage14.stable stage14.loaded 14 stage14.pc .x6 (c.events) id (by decide)
      (.Regidx 2) (.Regidx 6) 32 rfl c.frameBase (c.slot 32) rfl (slot_read c 4)
      (stack_slot c 32 (by decide) aligned) ((word_mem (by rfl : t14.mem = t.mem)).trans stateWord) (slot_loan e 4)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 14) (s := t14) same (by decide) sp14)
    · intro m; rfl
    · change Observation.mk _ _ ((t14.regs.get? .x2).map fun p => (false,p+32#64,8)) = _
      rw [sp14]; rfl
  have stage15 : AtSite c p s t15 15 := stage14.register .x6 (c.events) rfl rfl
  have sp15 : t15.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 14) (s := t14) (r := .x6) (other := .x2)
      (c.events) (by decide) (by decide) (by decide)).trans sp14
  have status15 : t15.regs.get? .x10 = some (QClose.status c.request) :=
    (unchanged (base := c.base) (i := 14) (s := t14) (r := .x6) (other := .x10)
      (c.events) (by decide) (by decide) (by decide)).trans status14
  have queue15 : t15.regs.get? .x6 = some (c.events) := updated _ (by decide)
  let t16 := advanceRegister c.base 15 t15 .x7 (c.request.connection)
  have edge15 : ClosedStep c p 15 t15 t16 := by
    apply ClosedStep.load e stage15.stable stage15.loaded 15 stage15.pc .x7 (c.request.connection) id (by decide)
      (.Regidx 2) (.Regidx 7) 40 rfl c.frameBase (c.slot 40) rfl (slot_read c 5)
      (stack_slot c 40 (by decide) aligned) ((word_mem (by rfl : t15.mem = t.mem)).trans connWord) (slot_loan e 5)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 15) (s := t15) same (by decide) sp15)
    · intro m; rfl
    · change Observation.mk _ _ ((t15.regs.get? .x2).map fun p => (false,p+40#64,8)) = _
      rw [sp15]; rfl
  have stage16 : AtSite c p s t16 16 := stage15.register .x7 (c.request.connection) rfl rfl
  have sp16 : t16.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 15) (s := t15) (r := .x7) (other := .x2)
      (c.request.connection) (by decide) (by decide) (by decide)).trans sp15
  have status16 : t16.regs.get? .x10 = some (QClose.status c.request) :=
    (unchanged (base := c.base) (i := 15) (s := t15) (r := .x7) (other := .x10)
      (c.request.connection) (by decide) (by decide) (by decide)).trans status15
  have conn16 : t16.regs.get? .x7 = some (c.request.connection) := updated _ (by decide)
  have off16 : t16.regs.get? .x5 = some offset :=
    (unchanged (base := c.base) (i := 15) (s := t15) (r := .x7) (other := .x5)
      c.request.connection (by decide) (by decide) (by decide)).trans
    ((unchanged (base := c.base) (i := 14) (s := t14) (r := .x6) (other := .x5)
      c.events (by decide) (by decide) (by decide)).trans off14)
  have queue16 : t16.regs.get? .x6 = some c.events :=
    (unchanged (base := c.base) (i := 15) (s := t15) (r := .x7) (other := .x6)
      c.request.connection (by decide) (by decide) (by decide)).trans queue15
  let record := c.events + offset
  let t17 := advanceRegister c.base 16 t16 .x6 record
  have edge16 : ClosedStep c p 16 t16 t17 := by
    apply ClosedStep.writeRegister e stage16.stable stage16.loaded 16 stage16.pc .x6 record (by decide) rfl
    intro m same
    exact ShellSize.RISCV64.execute_add m (.Regidx 6) (.Regidx 5) (.Regidx 6) c.events offset _
      (read6 m _ (read_prepared (base := c.base) (i := 16) (s := t16) same (by decide) queue16))
      (read5 m _ (read_prepared (base := c.base) (i := 16) (s := t16) same (by decide) off16)) rfl
  have stage17 : AtSite c p s t17 17 := stage16.register .x6 record rfl rfl
  have atRecord : t17.regs.get? .x6 = some record := updated _ (by decide)
  have conn17 : t17.regs.get? .x7 = some c.request.connection :=
    (unchanged (base := c.base) (i := 16) (s := t16) (r := .x6) (other := .x7)
      record (by decide) (by decide) (by decide)).trans conn16
  have sp17 : t17.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 16) (s := t16) (r := .x6) (other := .x2)
      record (by decide) (by decide) (by decide)).trans sp16
  have status17 : t17.regs.get? .x10 = some (QClose.status c.request) :=
    (unchanged (base := c.base) (i := 16) (s := t16) (r := .x6) (other := .x10)
      record (by decide) (by decide) (by decide)).trans status16
  let dest := c.queue ((reservation c.request).offset + 16)
  have effective : record + 16#64 = dest := VarintLength.RISCV64.address_offset _ _ _
  have rights : c.writable dest := .inr ⟨yes, .inr ⟨2, rfl⟩⟩
  have alignDest : dest.toNat % 8 = 0 := by
    have enough := (reservation_fits _ e.layout).mpr yes
    have bounds := QEvent.Reservation.bounds (reservation_layout _ e.layout) enough
    exact aligned_offset _ _ e.stateAligned (by have h := bounds.2.1; omega)
  let u := storeAdvanced p c.base 17 t17 dest c.request.connection
  have edge17 : ClosedStep c p 17 t17 u := by
    apply ClosedStep.store e stage17.stable stage17.loaded 17 stage17.pc (.Regidx 7) (.Regidx 6) 16 rfl
      record dest effective rights alignDest c.request.connection
    · intro m same
      exact read6 m _ (read_prepared (base := c.base) (i := 17) (s := t17) same (by decide) atRecord)
    · intro m same
      exact read7 m _ (read_prepared (base := c.base) (i := 17) (s := t17) same (by decide) conn17)
    · change Observation.mk _ _ ((t17.regs.get? .x6).map fun p => (true,p+16#64,8)) = _
      rw [atRecord]
      change Observation.mk _ _ (some (true, record + 16#64, 8)) = _
      rw [effective]; rfl
  have mem : u.mem = (patchWord t17 (p.physical dest) c.request.connection).mem := stored_mem _ _
  refine ⟨u, register_chain edge13 (register_chain edge14 (register_chain edge15
    (register_chain edge16 (register_chain edge17 (.done u))))), stage17.store e _ _ rights rfl,
    ?_, ?_, ?_, ?_⟩
  · exact (stored_reg (p := p) (base := c.base) (i := 17) (s := t17) (r := .x2)
      dest c.request.connection (by decide) (by decide)).trans sp17
  · exact (stored_reg (p := p) (base := c.base) (i := 17) (s := t17) (r := .x10)
      dest c.request.connection (by decide) (by decide)).trans status17
  · exact mem.trans ((patchWord_mem_congr _ _ _ _ memory).trans (finalMemory_yes e yes).symm)
  · exact (word_mem mem).trans ((end_queue_word e yes _).trans linkWord)

theorem ClosedRun.append {c : Call} {p : Mapping} {s t u : Machine} {xs ys : List Observation}
    (a : ClosedRun c p s xs t) (b : ClosedRun c p t ys u) : ClosedRun c p s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | next edge _ ih => exact .next edge (ih b)

theorem returned {c : Call} {p : Mapping} {s t u : Machine} (e : Entry c p s)
    (mid : LeafReturned c p s t u) :
    ∃ final, ClosedRun c p u (suffixTrace c) final ∧
      Stable p s final ∧ final.regs.get? .PC = some c.returnPC ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x1 = some c.returnPC ∧
      final.regs.get? .x10 = some (QClose.status c.request) ∧ final.mem = (result c p s).mem := by
  by_cases fit : c.request.fits
  · let t13 := fallThrough c 12 u
    have took : ClosedStep c p 12 u t13 := fallBranch e mid.resumeSite (by simpa [QClose.status, fit] using mid.status)
    have start : AtSite c p s t13 13 :=
      ⟨(mid.resumeSite.stable.put .nextPC _ rfl).put .PC _ rfl, mid.resumeSite.loaded.memory rfl,
        (read_put _ _ _).trans (congrArg some (next_pc _ 12 13 rfl))⟩
    have read (r : Register) (pc : r ≠ .PC) (np : r ≠ .nextPC) :
        t13.regs.get? r = u.regs.get? r := (read_put_other _ _ _ _ pc).trans (prepare_read np)
    obtain ⟨t18, body, epilogue, sp, status, mem, link⟩ :=
      success_body e fit start ((read .x2 (by decide) (by decide)).trans mid.sp)
        ((read .x10 (by decide) (by decide)).trans mid.status) mid.memory
    obtain ⟨final, tail, stable, pc, stack, ra, result, finalMem⟩ := finish e epilogue sp status link
    refine ⟨final, ?_, stable, pc, stack, ra, result, finalMem.trans mem⟩
    simpa only [suffixTrace, if_pos fit] using
      register_chain took (body.append tail)
  · let t18 := redirect c 12 u (sitePC c.base 18)
    have took : ClosedStep c p 12 u t18 := jumpBranch e mid.resumeSite (by simpa [QClose.status, fit] using mid.status)
    have at18 : AtSite c p s t18 18 :=
      ⟨redirect_stable mid.resumeSite _, mid.resumeSite.loaded.memory rfl, read_put _ _ _⟩
    have sp : t18.regs.get? .x2 = some c.frameBase :=
      (redirect_reg (c := c) (i := 12) (s := u) (r := .x2) _ (by decide) (by decide)).trans mid.sp
    have status : t18.regs.get? .x10 = some (QClose.status c.request) :=
      (redirect_reg (c := c) (i := 12) (s := u) (r := .x10) _ (by decide) (by decide)).trans mid.status
    have link : mappedBytes (p.view t18) (c.slot 0) 8 = c.returnPC :=
      (word_mem mid.memory).trans ((kept_spill e 0 (by decide)).trans (consumed_link e))
    obtain ⟨final, tail, stable, pc, stack, ra, result, finalMem⟩ := finish e at18 sp status link
    refine ⟨final, ?_, stable, pc, stack, ra, result, finalMem.trans (mid.memory.trans (finalMemory_no e fit).symm)⟩
    simpa only [suffixTrace, if_neg fit, List.nil_append] using register_chain took tail

end Libp2p.QClose.RISCV64
