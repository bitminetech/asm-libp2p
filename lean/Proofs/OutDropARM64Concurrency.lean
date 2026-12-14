import Proofs.OutDropARM64Serial
import Proofs.CopyARM64Schedule

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)
open Copy.ARM64 (DataAccess)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem fetch_patch {base : Addr} {s : State} {a : Addr} {b : BitVec 8}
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

private theorem observe_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr) :
    observe (patchState s a b) inst = observe s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem pair_store (m : Memory) (p a left right : Addr) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

private theorem word_read (s : State) (p a : Addr) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

private theorem word_write (s : State) (p a : Addr) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

private theorem grants_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr)
    (grant : granted s inst) (safe : PeerSafe (observe s inst) a)
    (widths : ∀ access ∈ (observe s inst).2, access.count = 8) :
    granted (patchState s a b) inst := by
  constructor
  · intro access member
    rw [observe_patch] at member
    obtain ⟨p, n, w⟩ := access
    have width := widths _ member
    change n = 8 at width
    subst n
    have allowed := grant.1 _ member
    cases w
    · exact word_read s p a b (safe.2 _ member) allowed
    · exact word_write s p a b allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

private theorem widths (s : State) (i : Fin 26) :
    ∀ access ∈ (observe s instructions[i.val]!).2, access.count = 8 := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 := by omega
  rcases sites with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    rw [eq]
    intro access member
    simp [observe, instructions, MemWidth.bytes] at member
    all_goals
    first
    | subst access <;> rfl
    | rcases member with rfl | rfl <;> rfl

private theorem readPatch (s : State) (p a : Addr) (b : BitVec 8) (apart : ¬ Span p 8 a) :
    (patchState s a b).mem.read64 p = s.mem.read64 p :=
  read64_patch _ _ _ _ (fun i eq => apart ⟨i.val, i.isLt, eq.symm⟩)

private theorem pairStoreEffect (base : Addr) (s : State) (mode : AddrMode) (left right : Reg)
    (aligned : mode.baseReg = .sp → s.spAligned = true)
    (w0 : s.mem.canWrite (evalAddrMode s mode).1 8 = true)
    (w1 : s.mem.canWrite ((evalAddrMode s mode).1 + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 left right mode) s =
      let (p, wb) := evalAddrMode s mode
      let written := s.setMem ((s.mem.write64 p (s.readReg64 left)).write64 (p + 8) (s.readReg64 right))
      ((match wb with | none => written | some (r, v) => written.writeReg64 r v)).advancePC := by
  cases mode <;> simp_all [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized] <;>
    split <;> simp_all

private theorem patchStoreReg (s : State) (m : Memory) (a : Addr) (b : BitVec 8)
    (r : Reg) (v : Addr) :
    ((s.setMem (m.write8 a b)).writeReg64 r v).advancePC =
      patchState ((s.setMem m).writeReg64 r v).advancePC a b := by
  cases r <;> rfl

private theorem patchStoreAdvance (s : State) (m : Memory) (a : Addr) (b : BitVec 8) :
    (s.setMem (m.write8 a b)).advancePC = patchState (s.setMem m).advancePC a b := rfl

private theorem patchAdvance (s : State) (a : Addr) (b : BitVec 8) :
    (patchState s a b).advancePC = patchState s.advancePC a b := rfl

private theorem pairWritePatch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (mode : AddrMode) (left right : Reg) (grant : granted s (.stp .W64 left right mode))
    (safe : PeerSafe (observe s (.stp .W64 left right mode)) a) :
    (program base).evalInst (.stp .W64 left right mode) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 left right mode) s) a b := by
  let p := (evalAddrMode s mode).1
  have first : (⟨p, 8, true⟩ : DataAccess) ∈ (observe s (.stp .W64 left right mode)).2 := by
    simp [observe, p]
  have second : (⟨p + 8#64, 8, true⟩ : DataAccess) ∈ (observe s (.stp .W64 left right mode)).2 := by
    simp [observe, p]
  have w0 : s.mem.canWrite p 8 = true := grant.1 _ first
  have w1 : s.mem.canWrite (p + 8#64) 8 = true := grant.1 _ second
  have ea : evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by cases mode <;> rfl
  have aligned : mode.baseReg = .sp → s.spAligned = true := grant.2
  rw [pairStoreEffect base s mode left right aligned w0 w1]
  rw [pairStoreEffect base (patchState s a b) mode left right aligned
    (by rw [ea]; exact word_write s p a b w0)
    (by rw [ea]; exact word_write s (p+8#64) a b w1)]
  simp only [ea]
  have commute := pair_store s.mem p a (s.readReg64 left) (s.readReg64 right) b
    (safe.2 _ first) (safe.2 _ second)
  dsimp [p] at commute
  generalize hp : evalAddrMode s mode = ad at commute ⊢
  obtain ⟨address, update⟩ := ad
  dsimp only at commute ⊢
  have registers (r : Reg) : (patchState s a b).readReg64 r = s.readReg64 r := by
    cases r <;> rfl
  have memory : (patchState s a b).mem = s.mem.write8 a b := rfl
  have set (m : Memory) : (patchState s a b).setMem m = s.setMem m := rfl
  simp only [registers, memory, set]
  rw [show (8 : Addr) = 8#64 from rfl, commute]
  cases update with
  | none => exact patchStoreAdvance s _ a b
  | some pair =>
    obtain ⟨r, v⟩ := pair
    exact patchStoreReg s _ a b r v

private theorem singleReadPatch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (pReg dst : Reg) (notStack : pReg ≠ .sp)
    (grant : granted s (.ldr .W64 .X64 false dst (.Offset pReg 0)))
    (safe : PeerSafe (observe s (.ldr .W64 .X64 false dst (.Offset pReg 0))) a) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset pReg 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false dst (.Offset pReg 0)) s) a b := by
  let p := s.readReg64 pReg
  have member : (⟨p, 8, false⟩ : DataAccess) ∈
      (observe s (.ldr .W64 .X64 false dst (.Offset pReg 0))).2 := by
    simp [observe, evalAddrMode, p]
  have away := safe.2 _ member
  have allowed := grant.1 _ member
  have r := word_read s p a b away allowed
  have read := readPatch s p a b away
  cases dst <;> simp_all [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, patchState,
    State.setMem, State.writeReg, State.writeReg64, State.readReg64, State.readReg, State.setPC, State.advancePC, p]

private theorem writeLengthPatch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (grant : granted s (.str .X64 x10 (.Offset x9 0)))
    (safe : PeerSafe (observe s (.str .X64 x10 (.Offset x9 0))) a) :
    (program base).evalInst (.str .X64 x10 (.Offset x9 0)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x10 (.Offset x9 0)) s) a b := by
  let p := s.readReg64 x9
  have member : (⟨p, 8, true⟩ : DataAccess) ∈ (observe s (.str .X64 x10 (.Offset x9 0))).2 := by
    simp [observe, evalAddrMode, p]
  have away := safe.2 _ member
  have allowed := grant.1 _ member
  have w := word_write s p a b allowed
  have commute := write64_commute_patch s.mem p a (s.readReg64 x10) b
    (fun i eq => away ⟨i.val, i.isLt, eq⟩)
  simp_all [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, patchState, State.setMem,
    State.readReg64, State.readReg, State.setPC, State.advancePC, p, x9, x10]

private theorem pairReadEffect (base : Addr) (s : State) (mode : AddrMode) (left right : Reg)
    (aligned : mode.baseReg = .sp → s.spAligned = true)
    (r0 : s.mem.canRead (evalAddrMode s mode).1 8 = true)
    (r1 : s.mem.canRead ((evalAddrMode s mode).1 + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false left right mode) s =
      let (p, wb) := evalAddrMode s mode
      let ready := match wb with | none => s | some (r,v) => s.writeReg64 r v
      ((ready.writeReg64 left (s.mem.read64 p)).writeReg64 right (s.mem.read64 (p+8))).advancePC := by
  cases mode <;> simp_all [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg] <;>
    split <;> simp_all

private theorem patchReg (s : State) (a : Addr) (b : BitVec 8) (r : Reg) (v : Addr) :
    (patchState s a b).writeReg64 r v = patchState (s.writeReg64 r v) a b := by
  cases r <;> rfl

private theorem pairReadPatch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (mode : AddrMode) (left right : Reg) (grant : granted s (.ldp .W64 false left right mode))
    (safe : PeerSafe (observe s (.ldp .W64 false left right mode)) a) :
    (program base).evalInst (.ldp .W64 false left right mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false left right mode) s) a b := by
  let p := (evalAddrMode s mode).1
  have first : (⟨p, 8, false⟩ : DataAccess) ∈ (observe s (.ldp .W64 false left right mode)).2 := by
    simp [observe, p]
  have second : (⟨p + 8#64, 8, false⟩ : DataAccess) ∈ (observe s (.ldp .W64 false left right mode)).2 := by
    simp [observe, p]
  have r0 : s.mem.canRead p 8 = true := grant.1 _ first
  have r1 : s.mem.canRead (p + 8#64) 8 = true := grant.1 _ second
  have ea : evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by cases mode <;> rfl
  have aligned : mode.baseReg = .sp → s.spAligned = true := grant.2
  have h0 := readPatch s p a b (safe.2 _ first)
  have h1 := readPatch s (p + 8#64) a b (safe.2 _ second)
  rw [pairReadEffect base s mode left right aligned r0 r1]
  rw [pairReadEffect base (patchState s a b) mode left right aligned
    (by rw [ea]; exact word_read s p a b (safe.2 _ first) r0)
    (by rw [ea]; exact word_read s (p + 8#64) a b (safe.2 _ second) r1)]
  simp only [ea]
  dsimp [p] at h0 h1
  generalize hp : evalAddrMode s mode = ad at h0 h1 ⊢
  obtain ⟨address, update⟩ := ad
  dsimp only at h0 h1 ⊢
  change (patchState s a b).mem.read64 (address + 8) = s.mem.read64 (address + 8) at h1
  rw [h0, h1]
  cases update with
  | none => simp only [patchReg, patchAdvance]
  | some pair => obtain ⟨r, v⟩ := pair; simp only [patchReg, patchAdvance]

private theorem wrapperPatch (base : Addr) (s : State) (i : Fin 26)
    (a : Addr) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observe s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 := by omega
  rcases sites with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    rw [eq] at grant safe ⊢
    first
    | exact pairWritePatch base s a b _ _ _ grant safe
    | exact pairReadPatch base s a b _ _ _ grant safe
    | exact singleReadPatch base s a b _ _ (by decide) grant safe
    | exact writeLengthPatch base s a b grant safe
    | rfl
    | simp [instructions, Program.evalInst, execInstWithSvc, patchState,
        State.readReg64, State.readReg, State.setMem, State.setPC, State.advancePC] <;>
      split <;> rfl

theorem Step.patch {base : Addr} {s t : State} {event : Event}
    (step : Step base s t event) (a : Addr) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | wrapper i pc live fetched grant =>
    have code : ¬ Span s.pc 4 a := safe.1
    have moved := Step.wrapper (s := patchState s a b) i pc live ((fetch_patch code).trans fetched)
      (grants_patch s a b _ grant safe (widths s i))
    rw [wrapperPatch base s i a b grant safe, observe_patch] at moved
    exact moved
  | copy actual =>
    rename_i i
    have apart : Copy.ARM64.Spares a (s.pc, Copy.ARM64.accessAt s i) := by
      constructor
      · intro j hit
        exact safe.1 ⟨j.val,j.isLt,hit.symm⟩
      · intro access member j hj hit
        exact safe.2 access member ⟨j,hj,hit⟩
    have moved := Step.copy (base := base) (actual.patch a b apart)
    rw [Copy.ARM64.dataAddrStable] at moved
    exact moved

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires base events s t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires base events s t) (writes : List Peer)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Event}
    (run : Retires base events s t) (slots : List (List Peer))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base events slots s (applyStateWrites t slots.flatten) := by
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
        exact .next step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.OutDrop.ARM64
