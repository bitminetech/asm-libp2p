import Proofs.ShellPollSetARM64Memory
import Proofs.ShellPollEventsARM64

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient)
open Libp2p.ShellPollEvents.ARM64 (read_advance read_write_gpr read_setMem read_setPC)

def replay (layout : Layout) (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay layout base ((program layout base).evalInst (instructions layout)[i]! s) rest

/-- Proof-local obligations for a concrete list of fetched instruction indices. -/
inductive Ready (layout : Layout) (base socket events index slot : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready layout base socket events index slot s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < (words layout).length) (loaded : HasImage layout base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions layout)[i]!)
      (event : observe s (instructions layout)[i]! = eventAt layout base socket events index slot i)
      (ready : Ready layout base socket events index slot ((program layout base).evalInst (instructions layout)[i]! s) rest) :
      Ready layout base socket events index slot s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {layout : Layout} {base socket events index slot : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready layout base socket events index slot s indices) :
    StepsN (program layout base) indices.length s (replay layout base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < (instructions layout).length := by cases layout <;> exact bound
    simpa only [getElem!_pos (instructions layout) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {layout : Layout} {base socket events index slot : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready layout base socket events index slot s indices) :
    Retires layout (program layout base) (indices.map (eventAt layout base socket events index slot)) s (replay layout base s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc grant event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions layout).length := by cases layout <;> exact bound
    have leaf : (instructions layout)[i]! ∈ instructions layout := by
      rw [getElem!_pos (instructions layout) i bound']
      exact List.getElem_mem _
    have fetched : (program layout base).fetchMem s.mem s.pc = some (instructions layout)[i]! := by
      rw [pc]
      simpa only [getElem!_pos (instructions layout) i bound'] using fetch_instruction loaded ⟨i, bound⟩
    exact .next (.exec running fetched leaf grant) ih

@[simp] theorem read_flags (s : State) (r : Reg) (flags : PState) :
    (s.setPState flags).readReg64 r = s.readReg64 r := rfl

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
@[simp] private theorem pc_setMem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_setMem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl

theorem index_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (program layout base).evalInst (instructions layout)[0]! s =
      (s.writeReg64 .x2 (indexWord s)).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x2 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg, indexWord]

theorem address_step (layout : Layout) (base : BitVec 64) (s : State) :
    (program layout base).evalInst (instructions layout)[1]! s =
      (s.writeReg64 .x3 (baseAddress layout (s.readReg64 .x3) (s.readReg64 .x2))).advancePC := by
  change (program layout base).evalInst
    (.addSubShift .W64 .ADD .x3 .x3 .x2 .LSL layout.shift) s = _
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, AddWithCarry64, State.writeReg,
    State.readReg, shift64, BitVec.setWidth_add _ _ (by decide : 64 ≤ 65), BitVec.add_comm, baseAddress]
  rw [Nat.mod_eq_of_lt (show layout.shift < 64 by cases layout <;> decide)]

theorem socket_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) (socketWidth layout) = true) :
    (program layout base).evalInst (instructions layout)[2]! s =
      (s.writeReg64 .x4 (socketValue layout s)).advancePC := by
  cases layout
  · change (if !s.mem.canRead (s.readReg64 .x0 + 0) 4 then _ else _) = _
    simp [socketWidth] at grant
    simp [grant, Memory.readSized, State.writeReg, socketAccess, socketValue]
  · change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
    simp [socketWidth] at grant
    simp [grant, Memory.readSized, State.writeReg, socketAccess, socketValue]

theorem write_socket_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x3) (socketWidth layout) = true) :
    (program layout base).evalInst (instructions layout)[3]! s =
      (s.setMem (writeSocket layout s.mem (s.readReg64 .x3) (s.readReg64 .x4))).advancePC := by
  cases layout
  · change (if !s.mem.canWrite (s.readReg64 .x3 + 0) 4 then _ else _) = _
    simp [socketWidth] at grant
    simp [grant, Memory.writeSized, socketAccess, writeSocket]
  · change (if !s.mem.canWrite (s.readReg64 .x3 + 0) 8 then _ else _) = _
    simp [socketWidth] at grant
    simp [grant, Memory.writeSized, socketAccess, writeSocket]

theorem read_events_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x1) 2 = true) :
    (program layout base).evalInst (instructions layout)[4]! s =
      (s.writeReg64 .x1 ((eventsValue s).setWidth 64)).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x1 + 0) 2 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg, eventsValue, BitVec.setWidth_setWidth]

theorem write_events_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (eventsAddress layout (s.readReg64 .x3)) 2 = true) :
    (program layout base).evalInst (instructions layout)[5]! s =
      (s.setMem (s.mem.write16 (eventsAddress layout (s.readReg64 .x3))
        ((s.readReg64 .x1).setWidth 16))).advancePC := by
  change (if !s.mem.canWrite (eventsAddress layout (s.readReg64 .x3)) 2 then _ else _) = _
  rw [grant]
  rfl

theorem write_revents_step (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (reventsAddress layout (s.readReg64 .x3)) 2 = true) :
    (program layout base).evalInst (instructions layout)[6]! s =
      (s.setMem (s.mem.write16 (reventsAddress layout (s.readReg64 .x3)) 0)).advancePC := by
  change (if !s.mem.canWrite (reventsAddress layout (s.readReg64 .x3)) 2 then _ else _) = _
  rw [grant]
  rfl

def finalState (layout : Layout) (base : BitVec 64) (s : State) : State :=
  replay layout base s path

set_option linter.unusedSimpArgs false in
theorem execution (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    Ready layout base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (record layout s) s path ∧
    let f := finalState layout base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory layout s ∧
      f.pc = s.readReg64 .lr ∧ f.status = s.status ∧ f.sp = s.sp ∧ f.trace = s.trace ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := (s.writeReg64 .x2 (indexWord s)).advancePC
  let b := (a.writeReg64 .x3 (record layout s)).advancePC
  let c := (b.writeReg64 .x4 (socketValue layout s)).advancePC
  let d := (c.setMem (socketMemory layout s)).advancePC
  let e := (d.writeReg64 .x1 ((eventsValue s).setWidth 64)).advancePC
  let f := (e.setMem (eventMemory layout s)).advancePC
  let g := (f.setMem (referenceMemory layout s)).advancePC
  let h := (g.writeReg64 .x0 0).advancePC
  have h0 : (program layout base).evalInst (instructions layout)[0]! s = a :=
    index_step layout base s entry.indexReadable
  have h1 : (program layout base).evalInst (instructions layout)[1]! a = b := by
    rw [address_step]
    simp only [a, b, record, read_advance, Reg.x2, Reg.x3, read_write_gpr]
    rfl
  have grant2 : b.mem.canRead (b.readReg64 .x0) (socketWidth layout) = true := by
    have at8 : s.mem.canRead (s.readReg64 .x0) 8 = true := entry.socketReadable
    change s.mem.canRead (s.readReg64 .x0) (socketWidth layout) = true
    cases layout
    · simp [socketWidth, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at at8 ⊢
      grind
    · exact at8
  have h2 : (program layout base).evalInst (instructions layout)[2]! b = c :=
    socket_step layout base b grant2
  have grant3 : c.mem.canWrite (c.readReg64 .x3) (socketWidth layout) = true := entry.socketWritable
  have h3 : (program layout base).evalInst (instructions layout)[3]! c = d :=
    write_socket_step layout base c grant3
  have socketP (address) : (socketMemory layout s).perm address = s.mem.perm address :=
    socket_perm _ _ _ _ _
  have eventP (address) : (eventMemory layout s).perm address = s.mem.perm address :=
    (events_perm _ _ _ _).trans (socketP address)
  have input (address) (inInput : InBytes address (s.readReg64 .x1) 8) :=
    outside_socketMemory layout s address (apart_input entry address .x1 inInput (by simp))
  have grant4 : d.mem.canRead (d.readReg64 .x1) 2 = true := by
    have at8 := entry.eventsReadable
    have v0 := input (s.readReg64 .x1) ⟨0, by simp⟩
    have v1 := input (s.readReg64 .x1 + 1#64) ⟨1, rfl⟩
    change (socketMemory layout s).canRead (s.readReg64 .x1) 2 = true
    simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.isLazyFree,
      Memory.rawPerm, Memory.perm, v0, v1] at at8 ⊢
    grind
  have value4 : eventsValue d = eventsValue s := by
    have v0 := input (s.readReg64 .x1) ⟨0, by simp⟩
    have v1 := input (s.readReg64 .x1 + 1#64) ⟨1, rfl⟩
    change (socketMemory layout s).read16 (s.readReg64 .x1) = _
    simp [eventsValue, Memory.read16, Memory.read8, v0, v1]
  have h4 : (program layout base).evalInst (instructions layout)[4]! d = e := by
    rw [read_events_step _ _ _ grant4, value4]
  have grant5 : e.mem.canWrite (eventsAddress layout (e.readReg64 .x3)) 2 = true := by
    change (socketMemory layout s).canWrite (eventsAddress layout (record layout s)) 2 = true
    unfold Memory.canWrite
    rw [allPerm_congr socketP]
    exact entry.eventsWritable
  have h5 : (program layout base).evalInst (instructions layout)[5]! e = f := by
    rw [write_events_step _ _ _ grant5]
    change (e.setMem ((socketMemory layout s).write16 (eventsAddress layout (record layout s))
      (((eventsValue s).setWidth 64).setWidth 16))).advancePC = f
    simp [f, eventMemory]
  have grant6 : f.mem.canWrite (reventsAddress layout (f.readReg64 .x3)) 2 = true := by
    change (eventMemory layout s).canWrite (reventsAddress layout (record layout s)) 2 = true
    unfold Memory.canWrite
    rw [allPerm_congr eventP]
    exact entry.reventsWritable
  have h6 : (program layout base).evalInst (instructions layout)[6]! f = g :=
    write_revents_step layout base f grant6
  have h7 : (program layout base).evalInst (instructions layout)[7]! g = h := rfl
  have h8 : (program layout base).evalInst (instructions layout)[8]! h = h.setPC (s.readReg64 .lr) := rfl
  have loadD : HasImage layout base d.mem :=
    agrees_loaded entry.loaded (fun address hit => outside_socketMemory layout s address (apart_code entry address hit))
  have loadF : HasImage layout base f.mem :=
    agrees_loaded entry.loaded (fun address hit => outside_eventMemory layout s address (apart_code entry address hit))
  have loadG : HasImage layout base g.mem :=
    agrees_loaded entry.loaded (fun address hit => outside_referenceMemory layout s address (apart_code entry address hit))
  have pc0 := entry.pc
  have pc1 : a.pc = base + 4#64 := by
    change s.pc + 4#64 = _
    rw [pc0]
  have pc2 : b.pc = base + 8#64 := by
    change a.pc + 4#64 = _
    rw [pc1]
    rw [BitVec.add_assoc]
    rfl
  have pc3 : c.pc = base + 12#64 := by
    change b.pc + 4#64 = _
    rw [pc2]
    rw [BitVec.add_assoc]
    rfl
  have pc4 : d.pc = base + 16#64 := by
    change c.pc + 4#64 = _
    rw [pc3]
    rw [BitVec.add_assoc]
    rfl
  have pc5 : e.pc = base + 20#64 := by
    change d.pc + 4#64 = _
    rw [pc4]
    rw [BitVec.add_assoc]
    rfl
  have pc6 : f.pc = base + 24#64 := by
    change e.pc + 4#64 = _
    rw [pc5]
    rw [BitVec.add_assoc]
    rfl
  have pc7 : g.pc = base + 28#64 := by
    change f.pc + 4#64 = _
    rw [pc6]
    rw [BitVec.add_assoc]
    rfl
  have pc8 : h.pc = base + 32#64 := by
    change g.pc + 4#64 = _
    rw [pc7]
    rw [BitVec.add_assoc]
    rfl
  have live := entry.running
  constructor
  · unfold path
    refine .next (by cases layout <;> decide) entry.loaded live (by simpa using pc0) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using entry.indexReadable
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc0, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h0]
    refine .next (by cases layout <;> decide) entry.loaded live (by simpa using pc1) ?_ ?_ ?_
    · trivial
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc1, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h1]
    refine .next (by cases layout <;> decide) entry.loaded live (by simpa using pc2) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using grant2
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc2, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h2]
    refine .next (by cases layout <;> decide) entry.loaded live (by simpa using pc3) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using grant3
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc3, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h3]
    refine .next (by cases layout <;> decide) loadD live (by simpa using pc4) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using grant4
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc4, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h4]
    refine .next (by cases layout <;> decide) loadD live (by simpa using pc5) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using grant5
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc5, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h5]
    refine .next (by cases layout <;> decide) loadF live (by simpa using pc6) ?_ ?_ ?_
    · cases layout <;> simpa [accessGranted, instructions, evalAddrMode, socketAccess, socketWidth, eventsAddress, reventsAddress] using grant6
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc6, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h6]
    refine .next (by cases layout <;> decide) loadG live (by simpa using pc7) ?_ ?_ ?_
    · trivial
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc7, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h7]
    refine .next (by cases layout <;> decide) loadG live (by simpa using pc8) ?_ ?_ ?_
    · trivial
    · cases layout <;> simp [eventAt, observe, instructions, evalAddrMode, pc8, socketAccess, socketWidth, eventsAddress, reventsAddress] <;> rfl
    rw [h8]
    exact .done _
  · simp only [finalState, path, replay, h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i frame
    have n0 : 0#5 ≠ i := fun e => frame (by simp [← e])
    have n1 : 1#5 ≠ i := fun e => frame (by simp [← e])
    have n2 : 2#5 ≠ i := fun e => frame (by simp [← e])
    have n3 : 3#5 ≠ i := fun e => frame (by simp [← e])
    have n4 : 4#5 ≠ i := fun e => frame (by simp [← e])
    simp [a, b, c, d, e, f, g, h, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, n0, n1, n2, n3, n4]

end Libp2p.ShellPollSet.ARM64
