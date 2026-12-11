import Requirements.GsReadyARM64
import Proofs.ShellAddressARM64Steps
import Proofs.ShellSizeARM64Steps
import Reference.GsReady

namespace Libp2p.GsReady.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside ambient compareFlags compare_carry)

def replay (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay base ((program base).evalInst (instructions)[i]! s) rest

theorem replay_append (base : BitVec 64) (s : State) (a b : List Nat) :
    replay base s (a ++ b) = replay base (replay base s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 14) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

/-- Proof-local obligations for a concrete list of fetched instruction indices. -/
inductive Ready (base input output : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready base input output s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < (words).length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions)[i]!)
      (event : observe s (instructions)[i]! = eventAt base input output i)
      (ready : Ready base input output ((program base).evalInst (instructions)[i]! s) rest) :
      Ready base input output s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {base input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base input output s indices) :
    StepsN (program base) indices.length s (replay base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < (instructions).length := bound
    simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base input output s indices) :
    Retires (program base) (indices.map (eventAt base input output)) s (replay base s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc grant event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions).length := bound
    have leaf : (instructions)[i]! ∈ instructions := by
      rw [getElem!_pos (instructions) i bound']
      exact List.getElem_mem _
    have fetched : (program base).fetchMem s.mem s.pc = some (instructions)[i]! := by
      rw [pc]
      simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩
    exact .next (.exec running fetched leaf grant) ih

@[simp] theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

@[simp] theorem read_flags (s : State) (r : Reg) (flags : PState) :
    (s.setPState flags).readReg64 r = s.readReg64 r := rfl

@[simp] theorem read_write_gpr (s : State) (x y : BitVec 5) (value : BitVec 64) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases e : x = y
  · subst y
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z]
  · have ne : y ≠ x := Ne.symm e
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, e, ne, z]

@[simp] private theorem pc_advancePC (s : State)  :
    (s.advancePC ).pc = s.pc + 4#64 := by rfl

@[simp] private theorem pc_setPState (s : State) (flags : PState) :
    (s.setPState flags).pc = s.pc := by rfl

@[simp] private theorem pc_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).pc = s.pc := by rfl

@[simp] private theorem mem_advancePC (s : State)  :
    (s.advancePC ).mem = s.mem := by rfl

@[simp] private theorem mem_setPState (s : State) (flags : PState) :
    (s.setPState flags).mem = s.mem := by rfl

@[simp] private theorem mem_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).mem = s.mem := by rfl

@[simp] private theorem status_advancePC (s : State)  :
    (s.advancePC ).status = s.status := by rfl

@[simp] private theorem status_setPState (s : State) (flags : PState) :
    (s.setPState flags).status = s.status := by rfl

@[simp] private theorem status_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).status = s.status := by rfl

@[simp] private theorem pc_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).pc = pc := rfl
@[simp] private theorem mem_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
@[simp] private theorem status_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).status = s.status := rfl
@[simp] theorem read_setPC (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_setMem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_setMem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] theorem read_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 .x1) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 56 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

def finalState (base : BitVec 64) (s : State) : State := replay base s (path s)

private theorem test_zero (s : State) (base : BitVec 64) :
    ((program base).evalInst instructions[4]! s).pstate.z =
      !(s.readReg64 x2).getLsbD 1 := by
  change ((s.readReg64 x2 &&& 2#64) == 0#64) = _
  rw [flags_mask]
  cases (s.readReg64 x2).getLsbD 1 <;> rfl

private theorem add_zero (s : State) (base : BitVec 64) :
    ((program base).evalInst instructions[7]! s).pstate.z =
      (s.readReg64 x2 == (-1 : BitVec 64)) := by
  change ((0#65 + (1#65 + (s.readReg64 x2).setWidth 65)).setWidth 64 == 0#64) = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide), BitVec.add_comm]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact sentinel _

@[simp] private theorem test_keeps_regs (base : BitVec 64) (s : State) (r : Reg) :
    ((program base).evalInst instructions[4]! s).readReg64 r = s.readReg64 r := rfl

@[simp] private theorem add_keeps_regs (base : BitVec 64) (s : State) (r : Reg) :
    ((program base).evalInst instructions[7]! s).readReg64 r = s.readReg64 r := rfl

private theorem keep_write (s : State) (x i : BitVec 5) (value : BitVec 64)
    (apart : i ≠ x) :
    ((s.writeReg64 (.gpr x) value).advancePC).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  rw [read_advance, read_write_gpr, if_neg (fun h => apart h.1.symm)]

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 8000000 in
theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) (s.readReg64 .x1) s (path s) ∧
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := (s.writeReg64 x2 ((peerState s).setWidth 64)).advancePC
  let b := (a.setPState (ShellAddress.ARM64.compare32 (peerState s) 1)).advancePC
  let c := b.advancePC
  let d := (c.writeReg64 x2 (peerFlags s)).advancePC
  let e := (program base).evalInst instructions[4]! d
  let f := e.advancePC
  let g := (f.writeReg64 x2 (peerStream s)).advancePC
  let h := (program base).evalInst instructions[7]! g
  let k := (h.writeReg64 x2 (result s)).advancePC
  let l := k.setPC (base + 44)
  have aPC : a.pc = base + 4 := by
    change s.pc + 4 = _
    rw [entry.pc]
  have bPC : b.pc = base + 8 := by
    change a.pc + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.pc = base + 12 := by
    change b.pc + 4 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.pc = base + 16 := by
    change c.pc + 4 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.pc = base + 20 := by
    change d.pc + 4 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.pc = base + 24 := by
    change e.pc + 4 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have gPC : g.pc = base + 28 := by
    change f.pc + 4 = _
    rw [fPC, BitVec.add_assoc]
    rfl
  have hPC : h.pc = base + 32 := by
    change g.pc + 4 = _
    rw [gPC, BitVec.add_assoc]
    rfl
  have kPC : k.pc = base + 36 := by
    change h.pc + 4 = _
    rw [hPC, BitVec.add_assoc]
    rfl
  have h0 : (program base).evalInst instructions[0]! s = a :=
    ShellAddress.ARM64.read32 _ _ _ _ _ (by decide) entry.stateReadable
  have h1 : (program base).evalInst instructions[1]! a = b := by
    rw [show instructions[1]! = .addSubImm .W32 .SUBS .xzr x2 1 false from rfl]
    rw [ShellAddress.ARM64.cmpImmediate]
    simp [a, b, x2]
  have condA : b.pstate.z = (peerState s == 1) :=
    ShellAddress.ARM64.compare32_zero _ _
  have h2 : (program base).evalInst instructions[2]! b =
      if peerState s = 1 then c else b.setPC (base + 40) := by
    rw [show instructions[2]! = .bCond .NE 32 from rfl, ShellAddress.ARM64.branchNe, condA, bPC]
    by_cases test : peerState s = 1
    · have yes : (peerState s == 1) = true := beq_iff_eq.mpr test
      rw [yes, if_pos test]
      rfl
    · have no : (peerState s == 1) = false :=
        Bool.eq_false_iff.mpr (fun yes => test (beq_iff_eq.mp yes))
      rw [no, if_neg test]
      change b.setPC (base + 8 + 32) = _
      rw [BitVec.add_assoc]
      rfl
  have h3 : (program base).evalInst instructions[3]! c = d :=
    ShellSize.ARM64.load base c x2 72 entry.flagsReadable
  have condB : e.pstate.z = !(peerFlags s).getLsbD 1 := by
    rw [show e = (program base).evalInst instructions[4]! d from rfl, test_zero]
    simp [d, x2]
  have h5 : (program base).evalInst instructions[5]! e =
      if (peerFlags s).getLsbD 1 then f else e.setPC (base + 40) := by
    rw [show instructions[5]! = .bCond .EQ 20 from rfl, ShellAddress.ARM64.branchEq, condB, ePC]
    cases (peerFlags s).getLsbD 1 <;> simp [f, BitVec.add_assoc]
  have h6 : (program base).evalInst instructions[6]! f = g :=
    ShellSize.ARM64.load base f x2 80 entry.streamReadable
  have condC : h.pstate.z = (peerStream s == (-1 : BitVec 64)) := by
    rw [show h = (program base).evalInst instructions[7]! g from rfl, add_zero]
    simp [g, x2]
  have h8 (state : peerState s = 1) (flag : (peerFlags s).getLsbD 1 = true) :
      (program base).evalInst instructions[8]! h = k := by
    change (h.writeReg64 x2 (if h.pstate.z then 0 else 1)).advancePC = _
    rw [condC]
    by_cases stream : peerStream s = (-1 : BitVec 64) <;>
      simp [k, result, reference, state, flag, stream]
  have h9 : (program base).evalInst instructions[9]! k = l := by
    rw [show instructions[9]! = .b 8 from rfl, ShellAddress.ARM64.branchAlways, kPC]
    simp [l, BitVec.add_assoc]
  have loaded := preserve_code base s entry (result s)
  have live := entry.running
  have sPC := entry.pc
  by_cases state : peerState s = 1
  · by_cases flag : (peerFlags s).getLsbD 1 = true
    · have gateA : (program base).evalInst instructions[2]! b = c := by simpa only [state, if_true, if_false] using h2
      have gateB : (program base).evalInst instructions[5]! e = f := by simpa only [flag, if_true, if_false] using h5
      let pre := l
      have readyReg : pre.readReg64 x2 = result s := by simp [pre, l, k, x2]
      have prePC : pre.pc = base + 44 := rfl
      let post := (pre.setMem (referenceMemory s)).advancePC
      let zero := (post.writeReg64 .x0 0).advancePC
      have putResult : (program base).evalInst instructions[11]! pre = post := by
        have grant : pre.mem.canWrite (pre.readReg64 .x1) 8 = true := entry.outputWritable
        rw [show instructions[11]! = .str .X64 x2 (.Offset .x1 0) from rfl]
        change (ShellSize.ARM64.program base).evalInst (.str .X64 x2 (.Offset .x1 0#64)) pre = _
        rw [ShellSize.ARM64.store base pre x2 .x1 (by decide) grant, readyReg]
        rfl
      have toZero : (program base).evalInst instructions[12]! post = zero := rfl
      have toReturn : (program base).evalInst instructions[13]! zero = zero.setPC (zero.readReg64 .lr) := rfl
      have postPC : post.pc = base + 48 := by change pre.pc + 4 = _; rw [prePC, BitVec.add_assoc]; rfl
      have zeroPC : zero.pc = base + 52 := by change post.pc + 4 = _; rw [postPC, BitVec.add_assoc]; rfl
      have sites : path s = [0,1,2,3,4,5,6,7,8,9,11,12,13] := by
        unfold path accessClass readClass
        rw [if_neg (fun no => no state), if_pos flag] <;> rfl
      constructor
      · rw [sites]
        refine .next (i := 0) (by decide) entry.loaded live (by simpa using sPC) (by exact entry.stateReadable) ?_ ?_
        · change (s.pc, some (s.readReg64 .x0 + 4, 4)) = _
          rw [sPC]
          simp [eventAt]
        rw [h0]
        refine .next (i := 1) (by decide) entry.loaded live (by simpa using aPC) trivial ?_ ?_
        · change (a.pc, none) = _
          rw [aPC]
          rfl
        rw [h1]
        refine .next (i := 2) (by decide) entry.loaded live (by simpa using bPC) trivial ?_ ?_
        · change (b.pc, none) = _
          rw [bPC]
          rfl
        rw [gateA]
        refine .next (i := 3) (by decide) entry.loaded live (by simpa using cPC) (by exact entry.flagsReadable) ?_ ?_
        · change (c.pc, some (s.readReg64 .x0 + 72, 8)) = _
          rw [cPC]
          rfl
        rw [h3]
        refine .next (i := 4) (by decide) entry.loaded live (by simpa using dPC) trivial ?_ ?_
        · change (d.pc, none) = _
          rw [dPC]
          rfl
        rw [show (program base).evalInst instructions[4]! d = e from rfl]
        refine .next (i := 5) (by decide) entry.loaded live (by simpa using ePC) trivial ?_ ?_
        · change (e.pc, none) = _
          rw [ePC]
          rfl
        rw [gateB]
        refine .next (i := 6) (by decide) entry.loaded live (by simpa using fPC) (by exact entry.streamReadable) ?_ ?_
        · change (f.pc, some (s.readReg64 .x0 + 80, 8)) = _
          rw [fPC]
          rfl
        rw [h6]
        refine .next (i := 7) (by decide) entry.loaded live (by simpa using gPC) trivial ?_ ?_
        · change (g.pc, none) = _
          rw [gPC]
          rfl
        rw [show (program base).evalInst instructions[7]! g = h from rfl]
        refine .next (i := 8) (by decide) entry.loaded live (by simpa using hPC) trivial ?_ ?_
        · change (h.pc, none) = _
          rw [hPC]
          rfl
        rw [h8 state flag]
        refine .next (i := 9) (by decide) entry.loaded live (by simpa using kPC) trivial ?_ ?_
        · change (k.pc, none) = _
          rw [kPC]
          rfl
        rw [h9]
        refine .next (i := 11) (by decide) entry.loaded live (by simpa using prePC) (by simpa [accessGranted, instructions, evalAddrMode] using entry.outputWritable) ?_ ?_
        · change (pre.pc, some (s.readReg64 .x1 + 0, 8)) = _
          rw [prePC]
          simp [eventAt]
        rw [putResult]
        refine .next (i := 12) (by decide) loaded live (by simpa using postPC) trivial ?_ ?_
        · change (post.pc, none) = _
          rw [postPC]
          rfl
        rw [toZero]
        refine .next (i := 13) (by decide) loaded live (by simpa using zeroPC) trivial ?_ (.done _)
        · change (zero.pc, none) = _
          rw [zeroPC]
          rfl
      · unfold finalState
        rw [sites]
        dsimp only [replay]
        rw [h0, h1, gateA, h3, show (program base).evalInst instructions[4]! d = e from rfl, gateB, h6, show (program base).evalInst instructions[7]! g = h from rfl, h8 state flag, h9, putResult, toZero, toReturn]
        refine ⟨rfl, rfl, rfl, live, rfl, rfl, ?_⟩
        intro i keep
        have k0 : i ≠ 0#5 := fun eq => keep (by rw [eq]; decide)
        have k2 : i ≠ 2#5 := fun eq => keep (by rw [eq]; decide)
        change ((post.writeReg64 (.gpr 0#5) 0).advancePC.setPC (zero.readReg64 .lr)).readReg64 (.gpr i) = _
        rw [read_setPC, keep_write _ _ _ _ k0]
        change ((pre.setMem (referenceMemory s)).advancePC).readReg64 (.gpr i) = _
        rw [read_advance, read_setMem]
        change (k.setPC (base + 44)).readReg64 (.gpr i) = _
        rw [read_setPC]
        change ((h.writeReg64 (.gpr 2#5) (result s)).advancePC).readReg64 (.gpr i) = _
        rw [keep_write _ _ _ _ k2]
        change ((program base).evalInst instructions[7]! g).readReg64 (.gpr i) = _
        rw [add_keeps_regs]
        change ((f.writeReg64 (.gpr 2#5) (peerStream s)).advancePC).readReg64 (.gpr i) = _
        rw [keep_write _ _ _ _ k2]
        change e.advancePC.readReg64 (.gpr i) = _
        rw [read_advance]
        change ((program base).evalInst instructions[4]! d).readReg64 (.gpr i) = _
        rw [test_keeps_regs]
        change ((c.writeReg64 (.gpr 2#5) (peerFlags s)).advancePC).readReg64 (.gpr i) = _
        rw [keep_write _ _ _ _ k2]
        change b.advancePC.readReg64 (.gpr i) = _
        rw [read_advance]
        change ((a.setPState (ShellAddress.ARM64.compare32 (peerState s) 1)).advancePC).readReg64 (.gpr i) = _
        rw [read_advance, read_flags]
        exact keep_write _ _ _ _ k2
    · have z : result s = 0 := by
        unfold result reference
        exact if_neg (fun pass => flag pass.2.1)
      have gateA : (program base).evalInst instructions[2]! b = c := by simpa only [state, if_true, if_false] using h2
      have gateB : (program base).evalInst instructions[5]! e = e.setPC (base + 40) := by simpa only [flag, if_true, if_false] using h5
      let bad := e.setPC (base + 40)
      let pre := (bad.writeReg64 x2 0).advancePC
      have badPC : bad.pc = base + 40 := rfl
      have setZero : (program base).evalInst instructions[10]! bad = pre := rfl
      have readyReg : pre.readReg64 x2 = result s := by rw [z]; simp [pre, x2]
      have prePC : pre.pc = base + 44 := by
        change base + 40 + 4 = base + 44
        rw [BitVec.add_assoc]
        rfl
      let post := (pre.setMem (referenceMemory s)).advancePC
      let zero := (post.writeReg64 .x0 0).advancePC
      have putResult : (program base).evalInst instructions[11]! pre = post := by
        have grant : pre.mem.canWrite (pre.readReg64 .x1) 8 = true := entry.outputWritable
        rw [show instructions[11]! = .str .X64 x2 (.Offset .x1 0) from rfl]
        change (ShellSize.ARM64.program base).evalInst (.str .X64 x2 (.Offset .x1 0#64)) pre = _
        rw [ShellSize.ARM64.store base pre x2 .x1 (by decide) grant, readyReg]
        rfl
      have toZero : (program base).evalInst instructions[12]! post = zero := rfl
      have toReturn : (program base).evalInst instructions[13]! zero = zero.setPC (zero.readReg64 .lr) := rfl
      have postPC : post.pc = base + 48 := by change pre.pc + 4 = _; rw [prePC, BitVec.add_assoc]; rfl
      have zeroPC : zero.pc = base + 52 := by change post.pc + 4 = _; rw [postPC, BitVec.add_assoc]; rfl
      have sites : path s = [0,1,2,3,4,5,10,11,12,13] := by
        unfold path accessClass readClass
        rw [if_neg (fun no => no state), if_neg flag] <;> rfl
      constructor
      · rw [sites]
        refine .next (i := 0) (by decide) entry.loaded live (by simpa using sPC) (by exact entry.stateReadable) ?_ ?_
        · change (s.pc, some (s.readReg64 .x0 + 4, 4)) = _
          rw [sPC]
          simp [eventAt]
        rw [h0]
        refine .next (i := 1) (by decide) entry.loaded live (by simpa using aPC) trivial ?_ ?_
        · change (a.pc, none) = _
          rw [aPC]
          rfl
        rw [h1]
        refine .next (i := 2) (by decide) entry.loaded live (by simpa using bPC) trivial ?_ ?_
        · change (b.pc, none) = _
          rw [bPC]
          rfl
        rw [gateA]
        refine .next (i := 3) (by decide) entry.loaded live (by simpa using cPC) (by exact entry.flagsReadable) ?_ ?_
        · change (c.pc, some (s.readReg64 .x0 + 72, 8)) = _
          rw [cPC]
          rfl
        rw [h3]
        refine .next (i := 4) (by decide) entry.loaded live (by simpa using dPC) trivial ?_ ?_
        · change (d.pc, none) = _
          rw [dPC]
          rfl
        rw [show (program base).evalInst instructions[4]! d = e from rfl]
        refine .next (i := 5) (by decide) entry.loaded live (by simpa using ePC) trivial ?_ ?_
        · change (e.pc, none) = _
          rw [ePC]
          rfl
        rw [gateB]
        refine .next (i := 10) (by decide) entry.loaded live (by simpa using badPC) trivial ?_ ?_
        · change (bad.pc, none) = _
          rw [badPC]
          rfl
        rw [setZero]
        refine .next (i := 11) (by decide) entry.loaded live (by simpa using prePC) (by simpa [accessGranted, instructions, evalAddrMode] using entry.outputWritable) ?_ ?_
        · change (pre.pc, some (s.readReg64 .x1 + 0, 8)) = _
          rw [prePC]
          simp [eventAt]
        rw [putResult]
        refine .next (i := 12) (by decide) loaded live (by simpa using postPC) trivial ?_ ?_
        · change (post.pc, none) = _
          rw [postPC]
          rfl
        rw [toZero]
        refine .next (i := 13) (by decide) loaded live (by simpa using zeroPC) trivial ?_ (.done _)
        · change (zero.pc, none) = _
          rw [zeroPC]
          rfl
      · unfold finalState
        rw [sites]
        dsimp only [replay]
        rw [h0, h1, gateA, h3, show (program base).evalInst instructions[4]! d = e from rfl, gateB, setZero, putResult, toZero, toReturn]
        refine ⟨rfl, rfl, rfl, live, rfl, rfl, ?_⟩
        intro i keep
        have k0 : i ≠ 0#5 := fun eq => keep (by rw [eq]; decide)
        have k2 : i ≠ 2#5 := fun eq => keep (by rw [eq]; decide)
        change ((post.writeReg64 (.gpr 0#5) 0).advancePC.setPC (zero.readReg64 .lr)).readReg64 (.gpr i) = _
        rw [read_setPC, keep_write _ _ _ _ k0]
        change ((pre.setMem (referenceMemory s)).advancePC).readReg64 (.gpr i) = _
        rw [read_advance, read_setMem]
        change ((bad.writeReg64 (.gpr 2#5) 0).advancePC).readReg64 (.gpr i) = _
        rw [keep_write _ _ _ _ k2]
        change (e.setPC (base + 40)).readReg64 (.gpr i) = _
        rw [read_setPC]
        change ((program base).evalInst instructions[4]! d).readReg64 (.gpr i) = _
        rw [test_keeps_regs]
        change ((c.writeReg64 (.gpr 2#5) (peerFlags s)).advancePC).readReg64 (.gpr i) = _
        rw [keep_write _ _ _ _ k2]
        change b.advancePC.readReg64 (.gpr i) = _
        rw [read_advance]
        change ((a.setPState (ShellAddress.ARM64.compare32 (peerState s) 1)).advancePC).readReg64 (.gpr i) = _
        rw [read_advance, read_flags]
        exact keep_write _ _ _ _ k2
  · have z : result s = 0 := by
      unfold result reference
      exact if_neg (fun pass => state pass.1)
    have gateA : (program base).evalInst instructions[2]! b = b.setPC (base + 40) := by simpa only [state, if_true, if_false] using h2
    let bad := b.setPC (base + 40)
    let pre := (bad.writeReg64 x2 0).advancePC
    have badPC : bad.pc = base + 40 := rfl
    have setZero : (program base).evalInst instructions[10]! bad = pre := rfl
    have readyReg : pre.readReg64 x2 = result s := by rw [z]; simp [pre, x2]
    have prePC : pre.pc = base + 44 := by
      change base + 40 + 4 = base + 44
      rw [BitVec.add_assoc]
      rfl
    let post := (pre.setMem (referenceMemory s)).advancePC
    let zero := (post.writeReg64 .x0 0).advancePC
    have putResult : (program base).evalInst instructions[11]! pre = post := by
      have grant : pre.mem.canWrite (pre.readReg64 .x1) 8 = true := entry.outputWritable
      rw [show instructions[11]! = .str .X64 x2 (.Offset .x1 0) from rfl]
      change (ShellSize.ARM64.program base).evalInst (.str .X64 x2 (.Offset .x1 0#64)) pre = _
      rw [ShellSize.ARM64.store base pre x2 .x1 (by decide) grant, readyReg]
      rfl
    have toZero : (program base).evalInst instructions[12]! post = zero := rfl
    have toReturn : (program base).evalInst instructions[13]! zero = zero.setPC (zero.readReg64 .lr) := rfl
    have postPC : post.pc = base + 48 := by change pre.pc + 4 = _; rw [prePC, BitVec.add_assoc]; rfl
    have zeroPC : zero.pc = base + 52 := by change post.pc + 4 = _; rw [postPC, BitVec.add_assoc]; rfl
    have sites : path s = [0,1,2,10,11,12,13] := by
      unfold path accessClass readClass
      rw [if_pos state] <;> rfl
    constructor
    · rw [sites]
      refine .next (i := 0) (by decide) entry.loaded live (by simpa using sPC) (by exact entry.stateReadable) ?_ ?_
      · change (s.pc, some (s.readReg64 .x0 + 4, 4)) = _
        rw [sPC]
        simp [eventAt]
      rw [h0]
      refine .next (i := 1) (by decide) entry.loaded live (by simpa using aPC) trivial ?_ ?_
      · change (a.pc, none) = _
        rw [aPC]
        rfl
      rw [h1]
      refine .next (i := 2) (by decide) entry.loaded live (by simpa using bPC) trivial ?_ ?_
      · change (b.pc, none) = _
        rw [bPC]
        rfl
      rw [gateA]
      refine .next (i := 10) (by decide) entry.loaded live (by simpa using badPC) trivial ?_ ?_
      · change (bad.pc, none) = _
        rw [badPC]
        rfl
      rw [setZero]
      refine .next (i := 11) (by decide) entry.loaded live (by simpa using prePC) (by simpa [accessGranted, instructions, evalAddrMode] using entry.outputWritable) ?_ ?_
      · change (pre.pc, some (s.readReg64 .x1 + 0, 8)) = _
        rw [prePC]
        simp [eventAt]
      rw [putResult]
      refine .next (i := 12) (by decide) loaded live (by simpa using postPC) trivial ?_ ?_
      · change (post.pc, none) = _
        rw [postPC]
        rfl
      rw [toZero]
      refine .next (i := 13) (by decide) loaded live (by simpa using zeroPC) trivial ?_ (.done _)
      · change (zero.pc, none) = _
        rw [zeroPC]
        rfl
    · unfold finalState
      rw [sites]
      dsimp only [replay]
      rw [h0, h1, gateA, setZero, putResult, toZero, toReturn]
      refine ⟨rfl, rfl, rfl, live, rfl, rfl, ?_⟩
      intro i keep
      have k0 : i ≠ 0#5 := fun eq => keep (by rw [eq]; decide)
      have k2 : i ≠ 2#5 := fun eq => keep (by rw [eq]; decide)
      change ((post.writeReg64 (.gpr 0#5) 0).advancePC.setPC (zero.readReg64 .lr)).readReg64 (.gpr i) = _
      rw [read_setPC, keep_write _ _ _ _ k0]
      change ((pre.setMem (referenceMemory s)).advancePC).readReg64 (.gpr i) = _
      rw [read_advance, read_setMem]
      change ((bad.writeReg64 (.gpr 2#5) 0).advancePC).readReg64 (.gpr i) = _
      rw [keep_write _ _ _ _ k2]
      change (b.setPC (base + 40)).readReg64 (.gpr i) = _
      rw [read_setPC]
      change ((a.setPState (ShellAddress.ARM64.compare32 (peerState s) 1)).advancePC).readReg64 (.gpr i) = _
      rw [read_advance, read_flags]
      exact keep_write _ _ _ _ k2

theorem actual_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    StepsN (program base) (path s).length s (finalState base s) :=
  (execution base s entry).1.retires

theorem observed_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    Retires (program base) (callTrace base s) s (finalState base s) :=
  (execution base s entry).1.observed

theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :=
  (execution base s entry).2

set_option linter.unusedSimpArgs false in
theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

end Libp2p.GsReady.ARM64
