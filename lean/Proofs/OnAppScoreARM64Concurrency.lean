import Proofs.OnAppScoreARM64Serial
import Proofs.PeerARM64Concurrency

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)
open Slot.ARM64 (x2 x3 x4 x5)
open Peer.ARM64 (PeerSafe)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

omit peerPlacement in
private theorem fetch_patch {base : Val} {s : State} {a : Val} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree : Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have distinct : q ≠ a := fun eq => away (eq ▸ member)
    simp [patchState, State.setMem, Memory.write8, distinct]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

omit placement peerPlacement in
private theorem observed_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr) :
    Peer.ARM64.observed (patchState s a b) inst = Peer.ARM64.observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

omit placement peerPlacement in
private theorem observed_pc (s : State) (inst : Instr) : (Peer.ARM64.observed s inst).1 = s.pc := rfl

omit placement peerPlacement in
private theorem pair_store (m : Memory) (p a left right : Val) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

omit placement peerPlacement in
private theorem word_read (s : State) (p a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

omit placement peerPlacement in
private theorem word_write (s : State) (p a : Val) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

omit placement peerPlacement in
private theorem data_agree (s : State) (p a : Val) (n : Nat) (b : BitVec 8)
    (avoid : ¬ Span p n a) : Agree (patchState s a b).mem s.mem p n := by
  intro q member
  have other : q ≠ a := fun eq => avoid (eq ▸ member)
  simp [patchState, State.setMem, Memory.write8, other]

omit placement peerPlacement in
private theorem grants_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr)
    (grant : Peer.ARM64.granted s inst) (safe : PeerSafe (Peer.ARM64.observed s inst) a) :
    Peer.ARM64.granted (patchState s a b) inst := by
  constructor
  · intro p n w member
    rw [observed_patch] at member
    have allowed := grant.1 p n w member
    cases w
    · exact (data_agree s p a n b (safe.2 p n false member)).canRead.trans allowed
    · exact (write8_allPerm _ _ _ _ _ _).trans allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

omit placement peerPlacement in
private theorem load_patch (s : State) (p a : Val) (b : BitVec 8) (dst : Reg)
    (away : ¬ Span p 8 a) :
    Handle.ARM64.load (patchState s a b) dst p = patchState (Handle.ARM64.load s dst p) a b := by
  unfold Handle.ARM64.load
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 p)).advancePC = _
  rw [read64_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)]
  rfl

omit placement peerPlacement in
private theorem store_patch (s : State) (p v a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    Handle.ARM64.store (patchState s a b) p v = patchState (Handle.ARM64.store s p v) a b := by
  change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq⟩)]
  rfl

omit placement peerPlacement in
private theorem stack_set_patch (s : State) (m : Memory) (sp a : Val) (b : BitVec 8) :
    ((s.setMem (m.write8 a b)).writeReg64 .sp sp).advancePC =
      patchState ((s.setMem m).writeReg64 .sp sp).advancePC a b := by
  simp [patchState, State.setMem, State.writeReg64, State.advancePC]

omit peerPlacement in
private theorem instruction_patch (base : Val) (s : State) (i : Fin 14)
    (a : Val) (b : BitVec 8) (grant : Peer.ARM64.granted s instructions[i.val]!)
    (safe : PeerSafe (Peer.ARM64.observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ j : Fin 14, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have p : s.sp + 18446744073709551568#64 = frame s := by unfold frame; bv_omega
    have first : (frame s,8,true) ∈ (Peer.ARM64.observed s instructions[0]!).2 := by
      change (frame s,8,true) ∈ [(s.sp + 18446744073709551568#64,8,true),
        (s.sp + 18446744073709551568#64 + 8#64,8,true)]
      rw [p]
      exact List.mem_cons_self
    have second : (frame s + 8#64,8,true) ∈ (Peer.ARM64.observed s instructions[0]!).2 := by
      change (frame s + 8#64,8,true) ∈ [(s.sp + 18446744073709551568#64,8,true),
        (s.sp + 18446744073709551568#64 + 8#64,8,true)]
      rw [p]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have align := grant.2 rfl
    have w0 := grant.1 _ _ _ first
    have w1 := grant.1 _ _ _ second
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    rw [eval_enter base (patchState s a b) align (word_write s _ a b w0) (word_write s _ a b w1),
      eval_enter base s align w0 w1]
    have memory := pair_store s.mem (frame s) a (s.readReg64 .x29) (s.readReg64 .lr) b
      (safe.2 _ _ _ first) (safe.2 _ _ _ second)
    exact congrArg (fun m => {s with mem := m, sp := frame s, pc := s.pc + 4}) memory
  · change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rw [eval_open_frame, eval_open_frame]
    rfl
  · let p := s.sp + 16#64
    have first : (p,8,true) ∈ (Peer.ARM64.observed s instructions[2]!).2 := List.mem_cons_self
    have second : (p + 8#64,8,true) ∈ (Peer.ARM64.observed s instructions[2]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have align := grant.2 rfl
    have w0 := grant.1 _ _ _ first
    have w1 := grant.1 _ _ _ second
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    rw [eval_save base (patchState s a b) align (word_write s _ a b w0) (word_write s _ a b w1),
      eval_save base s align w0 w1]
    exact congrArg (fun m => (s.setMem m).advancePC)
      (pair_store s.mem p a (s.readReg64 .x0) (s.readReg64 .x1) b
        (safe.2 _ _ _ first) (safe.2 _ _ _ second))
  · change (program base).evalInst instructions[3]! (patchState s a b) =
      patchState ((program base).evalInst instructions[3]! s) a b
    rw [eval_result_pointer, eval_result_pointer]
    rfl
  · rfl
  · let p := s.sp + 32#64
    have seen : (p,8,false) ∈ (Peer.ARM64.observed s instructions[5]!).2 := List.mem_cons_self
    have avoid := safe.2 _ _ _ seen
    have align := grant.2 rfl
    have readable := grant.1 _ _ _ seen
    have effect (t : State) (ok : t.spAligned = true) (r : t.mem.canRead (t.sp + 32#64) 8 = true) :
        (program base).evalInst instructions[5]! t = Handle.ARM64.load t x3 (t.sp + 32#64) := by
      simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, evalAddrMode, State.readReg64, AddrMode.baseReg, ok, r,
        Memory.readSized, State.writeReg, Handle.ARM64.load]
    change (program base).evalInst instructions[5]! (patchState s a b) =
      patchState ((program base).evalInst instructions[5]! s) a b
    rw [effect (patchState s a b) align (word_read s p a b avoid readable), effect s align readable]
    exact load_patch s p a b x3 avoid
  · change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    rw [branch_effect, branch_effect]
    rfl
  · let p := s.sp + 16#64
    have first : (p,8,false) ∈ (Peer.ARM64.observed s instructions[7]!).2 := List.mem_cons_self
    have second : (p + 8#64,8,false) ∈ (Peer.ARM64.observed s instructions[7]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have align := grant.2 rfl
    have r0 := grant.1 _ _ _ first
    have r1 := grant.1 _ _ _ second
    have left := safe.2 _ _ _ first
    have right := safe.2 _ _ _ second
    change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    rw [eval_load_args base (patchState s a b) align (word_read s _ a b left r0) (word_read s _ a b right r1),
      eval_load_args base s align r0 r1]
    have l := (data_agree s p a 8 b left).read64
    have r := (data_agree s (p + 8#64) a 8 b right).read64
    change (((patchState s a b).writeReg64 x4 ((patchState s a b).mem.read64 p)).writeReg64 x5
      ((patchState s a b).mem.read64 (p + 8#64))).advancePC = _
    rw [l, r]
    rfl
  · let p := s.readReg64 x5 + 8#64
    have seen : (p,8,false) ∈ (Peer.ARM64.observed s instructions[8]!).2 := List.mem_cons_self
    have avoid := safe.2 _ _ _ seen
    have readable := grant.1 _ _ _ seen
    change (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b
    rw [eval_read_score base (patchState s a b) (word_read s p a b avoid readable),
      eval_read_score base s readable]
    exact load_patch s p a b x6 avoid
  · change (program base).evalInst instructions[9]! (patchState s a b) =
      patchState ((program base).evalInst instructions[9]! s) a b
    rw [eval_add_offset, eval_add_offset]
    rfl
  · let p := s.readReg64 x4 + 120#64
    have seen : (p,8,true) ∈ (Peer.ARM64.observed s instructions[10]!).2 := List.mem_cons_self
    have writable := grant.1 _ _ _ seen
    change (program base).evalInst instructions[10]! (patchState s a b) =
      patchState ((program base).evalInst instructions[10]! s) a b
    rw [eval_write_score base (patchState s a b) (word_write s p a b writable),
      eval_write_score base s writable]
    exact store_patch s p _ a b (safe.2 _ _ _ seen)
  · change (program base).evalInst instructions[11]! (patchState s a b) =
      patchState ((program base).evalInst instructions[11]! s) a b
    rw [eval_zero, eval_zero]
    rfl
  · let p := s.sp
    have first : (p,8,false) ∈ (Peer.ARM64.observed s instructions[12]!).2 := List.mem_cons_self
    have second : (p + 8#64,8,false) ∈ (Peer.ARM64.observed s instructions[12]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have align := grant.2 rfl
    have r0 := grant.1 _ _ _ first
    have r1 := grant.1 _ _ _ second
    have left := safe.2 _ _ _ first
    have right := safe.2 _ _ _ second
    change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rw [return_regs base (patchState s a b) align (word_read s _ a b left r0) (word_read s _ a b right r1),
      return_regs base s align r0 r1]
    have l := (data_agree s p a 8 b left).read64
    have r := (data_agree s (p + 8#64) a 8 b right).read64
    change ((((patchState s a b).writeReg64 .sp (s.sp + 48#64)).writeReg64 .x29
      ((patchState s a b).mem.read64 p)).writeReg64 .lr
      ((patchState s a b).mem.read64 (p + 8#64))).advancePC = _
    rw [l, r]
    rfl
  · rfl

theorem Step.patch {base : Val} {s t : State} {event : Access}
    (step : Step base s t event) (a : Val) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | wrapper i running pc fetched grant =>
    have code : ¬ Span s.pc 4 a := by simpa only [observed_pc] using safe.1
    have moved := Step.wrapper (base := base) (s := patchState s a b) i running pc
      ((fetch_patch code).trans fetched) (grants_patch s a b _ grant safe)
    rw [instruction_patch base s i a b grant safe, observed_patch] at moved
    exact moved
  | peer step => exact .peer (step.patch a b safe)

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | next step remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.OnAppScore.ARM64
