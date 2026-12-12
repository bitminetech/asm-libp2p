import Requirements.PartialFlagsX86_64Equal
import Proofs.PartialFlagsX86_64Call
import Proofs.PartialFlagsX86_64Schedule
import X86.Effects

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Within StateEq may_readN)

private def observeInstruction (s : Cpu) (instruction : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, instruction.len, none, some (ea.addr s next, width.bytes)⟩
  | .bin .cmp width (.mem ea) _ | .bin .test width (.mem ea) _
  | .bin .add width _ (.mem ea) | .imulr width _ (.mem ea) _ =>
    ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .movx .zero _ width _ (.mem ea) => ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .ret => ⟨s.rip, instruction.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instruction.len, none, none⟩

private theorem exactObservation (s : Cpu) (i : Fin 20) :
    observationAt s i.val = observeInstruction s instructions[i.val]! := by
  obtain ⟨i, bound⟩ := i
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observationAt, dataRead, observeInstruction, instructions, sites, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_comm, BitVec.add_assoc]
  all_goals bv_omega

private theorem deterministic {rights : Rights} {base stop : Val} {s final : Cpu}
    {events : List Observation} (run : FirstReturn rights base stop s events final)
    {other : Cpu} {trace : List Observation} (repeatRun : FirstReturn rights base stop s trace other) :
    other = final ∧ trace = events := by
  induction run generalizing other trace with
  | done s ret =>
    cases repeatRun with
    | done => exact ⟨rfl, rfl⟩
    | next _ before => exact False.elim (before ret)
  | @next s final tail i before running fetched grant execute rest ih =>
    cases repeatRun with
    | done _ ret => exact False.elim (before ret)
    | @next _ _ _ j _ _ loaded _ _ further =>
      have decoded := Option.some.inj (loaded.symm.trans fetched)
      rw [decoded] at further
      obtain ⟨eq, traceEq⟩ := ih further
      refine ⟨eq, ?_⟩
      rw [traceEq, exactObservation s j, exactObservation s i, decoded]

private theorem endsAt {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

private theorem retiresBefore {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) (e : Observation) (seen : e ∈ events) :
    e.pc ≠ stop := by
  induction run with
  | done => simp at seen
  | next _ prior _ _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact prior
    · exact ih later

private theorem fieldByte (base : Val) (off i extent : Nat) (inside : off + i < extent) :
    Libp2p.VarintPut.X86_64.Region base extent (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  ⟨off + i, inside, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

set_option linter.unusedSimpArgs false

private theorem callWithin {rights : Rights} {base : Val} {s : Cpu} {bytes : Nat}
    (boundary : Boundary rights base s bytes) (o : Observation) (member : o ∈ events base s) :
    Within (readable s bytes) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp member
  have bound := bounded_sites (input s) i seen
  have peerActive (h : 6 ∈ path (input s)) : (input s).enabled ≠ 0#64 := by
    intro disabled
    simp [path, disabled] at h
  have topicActive (h : 12 ∈ path (input s)) : negotiated (input s).capability = true := by
    cases support : negotiated (input s).capability
    · by_cases disabled : (input s).enabled = 0#64 <;> simp [path, disabled, support] at h
    · rfl
  have topicEnabled (h : 12 ∈ path (input s)) : (input s).enabled ≠ 0#64 := by
    intro disabled
    simp [path, disabled] at h
  have header := boundary.geometry.header
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  constructor
  · intro a n read j fits
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [projected] at read
    all_goals obtain ⟨rfl, rfl⟩ := read
    · exact .inl (fieldByte _ stateConfigOffset j _ (by
        unfold stateConfigOffset stateSubscriptionTableOffset at *; omega))
    · exact .inr (.inl ⟨j, by omega, rfl⟩)
    · exact .inl (fieldByte _ statePeerTableOffset j _ (by
        unfold statePeerTableOffset stateSubscriptionTableOffset at *; omega))
    · have active := peerActive seen
      have peerBounds := peer_read_fits (boundary.geometry.activeTables active) (boundary.geometry.activePeer active)
      exact .inl (fieldByte _ _ j _ (by omega))
    · exact .inl (fieldByte _ stateTopicCountOffset j _ (by
        unfold stateTopicCountOffset stateSubscriptionTableOffset at *; omega))
    · exact .inr (.inl (fieldByte _ topicQueryOffset j _ (by unfold topicQueryOffset; omega)))
    · exact .inl (fieldByte _ stateSubscriptionTableOffset j _ (by omega))
    · have active := topicEnabled seen
      have subBounds := subscription_read_fits (boundary.geometry.activeTables active)
        (boundary.geometry.activePeer active) (boundary.geometry.activeTopic active (topicActive seen))
      exact .inl (fieldByte _ _ j _ (by omega))
    · exact .inr (.inr ⟨j, fits, rfl⟩)
  · intro a n written j fits
    by_cases store : i = 17
    · subst i
      obtain ⟨rfl, rfl⟩ := Option.some.inj written
      exact ⟨j, fits, rfl⟩
    · simp [projected, store] at written

private theorem traceLength (base : Val) (s : Cpu) : (events base s).length ≤ 19 := by
  unfold events trace path
  split <;> (try split) <;> simp

private theorem outputEvent (base : Val) (s : Cpu) :
    ∃ event ∈ events base s, event.write = some (s.regs.rdx, 8) := by
  refine ⟨projected base s.regs.rsp (input s) 17, List.mem_map.mpr ⟨17, ?_, rfl⟩, rfl⟩
  unfold path
  split <;> (try split) <;> simp

private theorem call {rights : Rights} {base : Val} {s : Cpu} {bytes : Nat}
    (boundary : Boundary rights base s bytes) :
    ∃ final, Run rights base s final ∧ final.regs.rax = 0#64 ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧ Preserved s final ∧
      final.mem = s.mem.writeSize .q s.regs.rdx (answer s) := by
  obtain ⟨located, traces, memory, pc, status, stack, live⟩ := referenceExecution rights base s bytes boundary
  have run := located.firstReturn pc boundary.externalReturn
  rw [traces] at run
  exact ⟨_, run, status, stack, live, located.preserved, memory⟩

private theorem writeFrame (s : Cpu) (writes : List Peer) :
    (applyWrites s writes).regs = s.regs ∧ (applyWrites s writes).ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons w pending ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem writeCell (s : Cpu) (writes : List Peer) (a : Val)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w pending ih =>
    change (applyWrites {s with mem := s.mem.write w.1 w.2} pending).mem.read a = _
    rw [ih _ (fun v h => apart v (List.mem_cons_of_mem _ h))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self)

private theorem concurrency : ConcurrencyClaim := by
  intro rights base s bytes boundary slots size allowed
  obtain ⟨serial, run, status, _, live, _, memory⟩ := call boundary
  obtain ⟨final, scheduled, same⟩ := run.schedule slots size
    (fun w member => (allowed w member).2.1) (fun w member => (allowed w member).2.2)
  have frame := writeFrame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have stillLive := (congrArg Cpu.ms same.1).trans frame.2
  obtain ⟨event, seen, wrote⟩ := outputEvent base s
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans status, stillLive.trans live, ?_⟩
  have unchanged : final.mem.readSize .q s.regs.rdx = serial.mem.readSize .q s.regs.rdx := by
    apply may_readN
    intro i bound
    rw [same.2]
    apply writeCell
    intro w member equal
    exact ((allowed w member).2.2 _ seen).2 _ _ wrote i bound equal.symm
  rw [unchanged, memory, readSize_writeSize_q]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro rights b s bytes boundary
    obtain ⟨final, run, zero, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, zero, by rw [memory, readSize_writeSize_q]⟩
  · intro rights b s bytes boundary
    obtain ⟨final, run, _, stack, live, ambient, _⟩ := call boundary
    exact ⟨final, run, live, endsAt run, stack, ambient⟩
  · intro rights b s bytes boundary
    obtain ⟨final, run, _, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, fun a outside => by rw [memory]; exact patchOutside _ _ _ _ outside,
      callWithin boundary⟩
  · intro rights b s bytes boundary
    obtain ⟨final, run, _, _, _, _, _⟩ := call boundary
    exact ⟨final, run, traceLength .., fun _ _ h => deterministic run h, retiresBefore run⟩
  · exact concurrency
  · intro rights b s t bytes source target table query result stack enabled support cap sub
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before, after, ?_⟩
    have eqQuery : (input s).query = (input t).query := query
    have eqState : (input s).state = (input t).state := table
    have eqOutput : (input s).output = (input t).output := result
    unfold events trace path
    rw [enabled, support, stack]
    apply List.map_congr_left
    intro site _
    unfold projected
    simp only [eqQuery, eqState, eqOutput, cap, sub]
  · intro rights b s bytes boundary
    obtain ⟨final, run, status, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro rights b s bytes boundary
    obtain ⟨final, run, _⟩ := call boundary
    exact ⟨final, run, traceLength ..⟩
  · intro rights b s bytes boundary
    obtain ⟨final, run, _, _, live, ambient, memory⟩ := call boundary
    exact ⟨final, run, live, ambient, memory⟩

end Libp2p.PartialFlags.X86_64
