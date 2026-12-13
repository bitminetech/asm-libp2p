import Proofs.StreamAppendRISCV64Store
import Proofs.StreamAppendRISCV64Prefix
import Proofs.DecayRISCV64Retire

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Observation aligned_sum)
open VarintLength.RISCV64 (aligned_offset patchWord)

set_option maxRecDepth 8000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def jumpTo (c : Call) (n : Fin 18) (t : Machine) (target : Word) : Machine :=
  put (put (prepared c n t) .nextPC target) .PC target

theorem jumpTo_other (c : Call) (n : Fin 18) (t : Machine) (target : Word) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (jumpTo c n t target).regs.get? r = t.regs.get? r := by
  simp only [jumpTo,prepared,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]

theorem jumpTo_stable {p : Placement} {s t : Machine} (c : Call) (n : Fin 18) (target : Word)
    (h : Stable p s t) : Stable p s (jumpTo c n t target) :=
  (((h.prepare n).put .nextPC target rfl).put .PC target rfl)

theorem jumpTo_image {p : Placement} {c : Call} {t : Machine} (n : Fin 18) (target : Word)
    (loaded : ImageMapped (p.view t) c.base) : ImageMapped (p.view (jumpTo c n t target)) c.base := loaded

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

theorem oneJump {p : Placement} {s t : Machine} {c : Call} (e : Entry c p s)
    (h : Stable p s t) (loaded : ImageMapped (p.view t) c.base) (n : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c n)) (seen : observe c n t = expectedEvent c n)
    (target : Word)
    (run : ∀ m : Machine, m.regs = (prepared c n t).regs → Stable p s m →
      (executeScalar (siteAt n).scalar).run m = .ok (.Retire_Success ()) (put m .nextPC target)) :
    ClosedSingle c p (expectedEvent c n) t (jumpTo c n t target) := by
  intro ws safe
  let u := applyPeerWrites t ws
  let m := prepared c n u
  have live : Stable p s u := stablePeers h safe
  have regs : m.regs = (prepared c n t).regs := by
    dsimp only [m,u]
    rw [preparedPeers,applyPeerWrites_regs]
  have lifted : Step c (expectedEvent c n) u (jumpTo c n u target) := by
    exact atSite e live n (by simpa only [u,applyPeerWrites_regs] using pc)
      (imagePeers loaded safe) ((observePeers c n t ws).trans seen)
      (run m regs (live.prepare n)) target (read_put _ _ _)
  simpa only [u,jumpTo,preparedPeers,put_peers] using lifted

theorem tailBranch {p : Placement} {s t : Machine} {c : Call}
    (e : Entry c p s) (h : PrefixResult c p s t) :
    ClosedSingle c p (expectedEvent c 8) t
      (if c.input.queue.isEmpty then put (prepared c 8 t) .PC (sitePC c 9)
       else jumpTo c 8 t (sitePC c 11)) := by
  have image : ImageMapped (p.view t) c.base := by
    simpa only [ImageMapped,Placement.view,h.memory] using e.image
  have targetEq : sitePC c 8 + sign_extend (m := 64) (8#13) = sitePC c 11 := by
    change c.base + 20#64 + 8#64 = c.base + 28#64
    simp [BitVec.add_assoc]
  have align : Sail.BitVec.access (sitePC c 8 + sign_extend (m := 64) (8#13)) 0 = 0#1 := by
    rw [targetEq]
    exact aligned_offset c.base e.even 28 (by decide)
  have run (m : Machine) (regs : m.regs = (prepared c 8 t).regs) (sm : Stable p s m) :=
    Decay.RISCV64.execute_branch m (.Regidx 13) (.Regidx 14) .BNE
      (last c.input.queue) noneOffset (sitePC c 8) 8
      (by rw [regs]; exact read_prepared (c := c) (n := 8) (by decide) h.pc)
      (by apply readX13; rw [regs]; exact read_prepared (by decide) h.tail)
      (by apply readX14; rw [regs]; exact read_prepared (by decide) h.sentinel)
      align (e.profile _ sm).1
  have take : Decay.RISCV64.branchTaken .BNE (last c.input.queue) noneOffset = !c.input.queue.isEmpty := by
    change Bool.not (last c.input.queue == noneOffset) = _
    rw [queueEmpty e.wellFormed]
  cases empty : c.input.queue.isEmpty
  · simp only [Bool.false_eq_true,if_false]
    apply oneJump e h.stable image 8 h.pc rfl
    intro m regs sm
    change (execute_BTYPE 8 (.Regidx 14) (.Regidx 13) .BNE).run m = _
    rw [run m regs sm,take,empty]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ())
      (put m .nextPC (sitePC c 8 + sign_extend (m := 64) (8#13))) =
      EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .nextPC (sitePC c 11))
    rw [targetEq]
  · simp only [if_true]
    intro ws safe
    let u := applyPeerWrites t ws
    let m := prepared c 8 u
    have live : Stable p s u := stablePeers h.stable safe
    have regs : m.regs = (prepared c 8 t).regs := by
      dsimp only [m,u]
      rw [preparedPeers,applyPeerWrites_regs]
    have adjacent : nextPC c 8 = sitePC c 9 := by
      unfold nextPC sitePC address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have lifted : Step c (expectedEvent c 8) u (put m .PC (sitePC c 9)) := by
      apply atSite e live 8 (by simpa only [u,applyPeerWrites_regs] using h.pc)
        (imagePeers image safe) ((observePeers c 8 t ws).trans rfl) (u := m)
      · change (execute_BTYPE 8 (.Regidx 14) (.Regidx 13) .BNE).run m = _
        rw [run m regs (live.prepare 8),take,empty]
        rfl
      · rw [← adjacent]
        exact read_put u .nextPC (nextPC c 8)
    simpa only [m,u,preparedPeers,put_peers] using lifted

def linkWord (i : Input) : Word × Word := (updatedLink i, i.incoming.offset)

theorem linkAllowed (i : Input) : linkWord i ∈ writes i := List.mem_cons_self

def branchPath (c : Call) : List (Fin 18) :=
  8 :: (if c.input.queue.isEmpty then [9,10] else [11,12])

structure Linked (c : Call) (p : Placement) (initial mid final : Machine) : Prop where
  path : PrefixPath c p ((branchPath c).map (expectedEvent c)) mid final
  pc : final.regs.get? .PC = some (sitePC c 13)
  memory : final.mem = (patchWord initial (p.physical (updatedLink c.input)) c.input.incoming.offset).mem
  stable : Stable p initial final
  image : ImageMapped (p.view final) c.base
  offset : final.regs.get? .x11 = some c.input.incoming.offset
  slot : final.regs.get? .x12 = some c.input.slot
  length : final.regs.get? .x15 = some (incomingLength c.input)
  count : final.regs.get? .x16 = some (oldCount c.input)

theorem runBranch {p : Placement} {s t : Machine} {c : Call}
    (e : Entry c p s) (h : PrefixResult c p s t) :
    ∃ u, Linked c p s t u := by
  let i := c.input
  have img : ImageMapped (p.view t) c.base := by
    simpa only [ImageMapped,Placement.view,h.memory] using e.image
  have alignSlot : i.slot.toNat % 8 = 0 :=
    aligned_sum _ _ 8 (by decide) e.wellFormed.aligned.1 e.wellFormed.aligned.2.2
  let w := linkWord i
  have allow := linkAllowed i
  have edge8 := tailBranch e h
  cases tail : i.queue.getLast? with
  | none =>
    have empty : i.queue = [] := List.getLast?_eq_none_iff.mp tail
    let a := put (prepared c 8 t) .PC (sitePC c 9)
    let b := storeAdvance c p 9 a w
    let f := jumpTo c 10 b (sitePC c 13)
    have first : ClosedSingle c p (expectedEvent c 8) t a := by simpa [i,empty,a] using edge8
    have pcA : a.regs.get? .PC = some (sitePC c 9) := read_put _ _ _
    have stableA : Stable p s a := (h.stable.prepare 8).put .PC _ rfl
    have imgA : ImageMapped (p.view a) c.base := img
    have keepsA (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
        a.regs.get? r = t.regs.get? r := by
      simp only [a,prepared,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
    have slotA : a.regs.get? .x12 = some i.slot :=
      (keepsA .x12 (by decide) (by decide)).trans h.slot
    have inA : a.regs.get? .x11 = some i.incoming.offset :=
      (keepsA .x11 (by decide) (by decide)).trans h.offset
    have link : w.1 = address i.slot headOffset := by simp [w,linkWord,updatedLink,i,tail]
    have second : ClosedSingle c p (expectedEvent c 9) a b := by
      refine oneStore (t := a) e stableA imgA 9 pcA ?_ w allow ?_ (.Regidx 11) (.Regidx 12) 88 i.slot ?_ ?_ ?_ rfl
      · simp [observe,expectedEvent,data, (show (9 : Fin 18).val = 9 from rfl),slotA,i,show updatedLink c.input = address c.input.slot headOffset from link]
      · rw [link]
        exact aligned_sum _ _ 8 (by decide) alignSlot (by decide)
      · rw [link]
        rfl
      · intro m regs; apply readX12; rw [regs]; exact read_prepared (by decide) slotA
      · intro m regs; apply readX11; rw [regs]; exact read_prepared (by decide) inA
    have pcB : b.regs.get? .PC = some (sitePC c 10) :=
      storeAdvance_pc (c := c) (p := p) (t := a) (w := w) (n := 9) (k := 10) rfl
    have stableB : Stable p s b :=
      (stableStore (w := w) e (stableA.prepare (c := c) 9) allow).put .PC _ rfl
    have imgB : ImageMapped (p.view b) c.base := patchImage (w := w) e allow imgA
    have third : ClosedSingle c p (expectedEvent c 10) b f := by
      apply oneJump e stableB imgB 10 pcB rfl (sitePC c 13)
      intro m regs stableM
      change (execute_JAL 6 (.Regidx 0)).run m = _
      have dest : sitePC c 10 + sign_extend (m := 64) (6#21) = sitePC c 13 := by
        change c.base + 26#64 + 6#64 = c.base + 32#64
        simp [BitVec.add_assoc]
      exact VarintLength.RISCV64.execute_relative_jump _ _ _ _ _
        (by rw [regs]; exact read_prepared (by decide) pcB) (by rw [regs]; exact read_put _ _ _) dest
        (aligned_offset c.base e.even 32 (by decide)) ⟨(e.profile _ stableM).1,(e.profile _ stableM).2⟩
    have memory : f.mem = (patchWord s (p.physical w.1) w.2).mem :=
      (storeAdvance_mem c p 9 a w).trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h.memory)
    have reads (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) : f.regs.get? r = t.regs.get? r :=
      (jumpTo_other c 10 b _ r pc next).trans
      ((storeAdvance_read (c := c) (p := p) (n := 9) (t := a) (w := w) pc next).trans
        (keepsA r pc next))
    refine ⟨f,⟨?_,read_put _ _ _,memory,jumpTo_stable c 10 _ stableB,jumpTo_image 10 _ imgB,
      (reads .x11 (by decide) (by decide)).trans h.offset,(reads .x12 (by decide) (by decide)).trans h.slot,
      (reads .x15 (by decide) (by decide)).trans h.length,(reads .x16 (by decide) (by decide)).trans h.count⟩⟩
    simpa [branchPath,i,empty] using PrefixPath.next first (PrefixPath.next second (PrefixPath.next third (.done f)))
  | some tailChunk =>
    have notEmpty : i.queue.isEmpty = false := by cases q : i.queue <;> simp_all [i]
    let a := jumpTo c 8 t (sitePC c 11)
    let b := advance c 11 a .x13 w.1
    let f := storeAdvance c p 12 b w
    have first : ClosedSingle c p (expectedEvent c 8) t a := by simpa [i,a,notEmpty] using edge8
    have pcA : a.regs.get? .PC = some (sitePC c 11) := read_put _ _ _
    have stableA : Stable p s a := jumpTo_stable c 8 _ h.stable
    have imgA : ImageMapped (p.view a) c.base := jumpTo_image 8 _ img
    have tailA : a.regs.get? .x13 = some tailChunk.offset := by
      rw [jumpTo_other c 8 t _ .x13 (by decide) (by decide)]
      simpa [last,i,tail] using h.tail
    have stateA : a.regs.get? .x10 = some i.state :=
      (jumpTo_other c 8 t _ .x10 (by decide) (by decide)).trans h.state
    have link : w.1 = i.state + tailChunk.offset := by simp [w,linkWord,updatedLink,i,tail,address,nextOffset]
    have second : ClosedSingle c p (expectedEvent c 11) a b := by
      apply onePure e stableA imgA 11 pcA rfl .x13 _ (by decide)
      intro m regs
      change (execute_RTYPE (.Regidx 10) (.Regidx 13) (.Regidx 13) .ADD).run m = _
      rw [link,BitVec.add_comm i.state tailChunk.offset]
      exact ShellSize.RISCV64.execute_add _ _ _ _ tailChunk.offset i.state _
        (by apply readX13; rw [regs]; exact read_prepared (by decide) tailA)
        (by apply readX10; rw [regs]; exact read_prepared (by decide) stateA) rfl
    have pcB : b.regs.get? .PC = some (sitePC c 12) :=
      advance_pc (c := c) (n := 11) (m := 12) (t := a) (r := .x13) rfl
    have stableB : Stable p s b := advance_stable (c := c) (n := 11) (r := .x13) w.1 stableA rfl
    have imgB : ImageMapped (p.view b) c.base := advance_image .x13 w.1 imgA
    have tailB : b.regs.get? .x13 = some w.1 := advance_read (c := c) (n := 11) (t := a) (r := .x13) (by decide)
    have reads (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (other : r ≠ .x13) :
        b.regs.get? r = t.regs.get? r :=
      (advance_other (c := c) (n := 11) (t := a) (v := w.1) pc next other).trans
        (jumpTo_other c 8 t _ r pc next)
    have inputB : b.regs.get? .x11 = some i.incoming.offset :=
      (reads .x11 (by decide) (by decide) (by decide)).trans h.offset
    have third : ClosedSingle c p (expectedEvent c 12) b f := by
      refine oneStore (t := b) e stableB imgB 12 pcB ?_ w allow ?_ (.Regidx 11) (.Regidx 13) 0 w.1 ?_ ?_ ?_ rfl
      · simp [observe,expectedEvent,data,(show (12 : Fin 18).val = 12 from rfl),tailB,w,linkWord,i]
      · rw [link]
        exact aligned_sum _ _ 8 (by decide) e.wellFormed.aligned.1
          (e.wellFormed.live tailChunk (List.mem_append_left _ (lastKnown tail))).2.2.2.1
      · exact BitVec.add_zero _
      · intro m regs; apply readX13; rw [regs]; exact read_prepared (by decide) tailB
      · intro m regs; apply readX11; rw [regs]; exact read_prepared (by decide) inputB
    have memory : f.mem = (patchWord s (p.physical w.1) w.2).mem :=
      (storeAdvance_mem c p 12 b w).trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h.memory)
    have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (other : r ≠ .x13) :
        f.regs.get? r = t.regs.get? r :=
      (storeAdvance_read (c := c) (p := p) (n := 12) (t := b) (w := w) pc next).trans (reads r pc next other)
    refine ⟨f,⟨?_,storeAdvance_pc (n := 12) (k := 13) rfl,memory,
      (stableStore (w := w) e (stableB.prepare (c := c) 12) allow).put .PC _ rfl,patchImage (w := w) e allow imgB,
      (kept .x11 (by decide) (by decide) (by decide)).trans h.offset,
      (kept .x12 (by decide) (by decide) (by decide)).trans h.slot,
      (kept .x15 (by decide) (by decide) (by decide)).trans h.length,
      (kept .x16 (by decide) (by decide) (by decide)).trans h.count⟩⟩
    simpa [branchPath,i,notEmpty] using PrefixPath.next first (PrefixPath.next second (PrefixPath.next third (.done f)))

end Libp2p.StreamAppend.RISCV64
