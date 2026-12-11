import Proofs.ShellSockaddrARM64Execution

set_option maxHeartbeats 1200000

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient)
open Libp2p.ShellRoom.ARM64 (read_write_gpr read_advance read_setPC read_setMem)

structure Result (s t : State) : Prop where
  memory : Frame s.mem t.mem (OutputBytes s)
  returned : t.pc = s.readReg64 .lr
  status : t.readReg64 .x0 = 0#64
  running : t.status = s.status
  stack : t.sp = s.sp
  reg : ∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5, 12#5] → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  environment : ambient t = ambient s

private def prefixSite (v6 : Bool) : Nat := if v6 then 16 else 7
private def lengthSite (v6 : Bool) : Nat := prefixSite v6 + 5

theorem commitAddress {layout : Layout} {base : Addr} {s t : State} (v6 : Bool)
    (entry : Entry layout base s) (stable : Stable s t)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * lengthSite v6)) :
    ∃ f, Result s f ∧ f.mem = t.mem.write64 (s.readReg64 .x2) (nativeLength v6) ∧
      Retires layout (program layout base) (traceEvents base s (List.range' (lengthSite v6) 4)) t f := by
  let i := lengthSite v6
  let len := nativeLength v6
  let t1 := (t.writeReg64 x11 len).advancePC
  have h1 : Stable s t1 := (stable.writeReg 11 _ (by decide)).advance
  have p1 : t1.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := nextPC base _ i pc
  have inst0 : ∀ (bound : i < (instructions layout).length),
      (instructions layout)[i]'bound = Instr.moveWide .W64 .MOVZ x11 (len.setWidth 16) 0 := by
    cases v6 <;> exact fun _ => rfl
  have step0 : ObservedStep layout (program layout base) t t1
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i) := by
    have bound : i < 25 := by cases v6 <;> decide
    apply onSite entry stable ⟨i, bound⟩ pc
    rw [inst0]
    have widen : (len.setWidth 16).setWidth 64 = len := by cases v6 <;> rfl
    simpa only [t1, widen] using move64 (program layout base) t x11 (len.setWidth 16)
  let t2 := (t1.setMem (t1.mem.write64 (s.readReg64 .x2) len)).advancePC
  have h2 : Stable s t2 := (h1.storeMem _ (lengthStore len)).advance
  have p2 : t2.pc = base + BitVec.ofNat 64 (4 * (i + 1 + 1)) := nextPC base _ _ p1
  have inst1 : ∀ (bound : i + 1 < (instructions layout).length),
      (instructions layout)[i + 1]'bound = Instr.str .X64 x11 (.Offset .x2 0) := by
    cases v6 <;> exact fun _ => rfl
  have step1 : ObservedStep layout (program layout base) t1 t2
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1)) := by
    have bound : i + 1 < 25 := by cases v6 <;> decide
    apply onSite entry h1 ⟨i + 1, bound⟩ p1
    rw [inst1]
    have grant : t1.mem.canWrite (t1.readReg64 .x2 + 0#64) MemWidth.X64.bytes = true := by
      simpa only [h1.length, BitVec.add_zero] using h1.lengthGrant entry
    have value : t1.readReg64 x11 = len := by simp [t1, x11, read_write_gpr]
    simpa only [t2, value, h1.length, Memory.writeSized, BitVec.add_zero, show (0 : Addr) = 0#64 from rfl] using
      store (program layout base) t1 .X64 x11 .x2 0 (by decide) grant
  let t3 := (t2.writeReg64 .x0 0).advancePC
  have p3 : t3.pc = base + BitVec.ofNat 64 (4 * (i + 1 + 1 + 1)) := nextPC base _ _ p2
  have inst2 : ∀ (bound : i + 1 + 1 < (instructions layout).length),
      (instructions layout)[i + 1 + 1]'bound = Instr.moveWide .W64 .MOVZ .x0 0 0 := by
    cases v6 <;> exact fun _ => rfl
  have step2 : ObservedStep layout (program layout base) t2 t3
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1 + 1)) := by
    have bound : i + 1 + 1 < 25 := by cases v6 <;> decide
    apply onSite entry h2 ⟨i + 1 + 1, bound⟩ p2
    rw [inst2]
    exact move64 (program layout base) t2 .x0 0
  let f := t3.setPC (t3.readReg64 .lr)
  have bound : i + 1 + 1 + 1 < (words layout).length := by cases layout <;> cases v6 <;> decide
  have retWord : (instructions layout)[i + 1 + 1 + 1]'bound = Instr.ret .lr := by cases v6 <;> rfl
  have step3 : ObservedStep layout (program layout base) t3 f
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1 + 1 + 1)) := by
    have fetchRet : (program layout base).fetchMem t3.mem t3.pc = some (.ret .lr) := by
      rw [p3]
      have loaded : HasImage layout base t3.mem := by
        change HasImage layout base t2.mem
        exact h2.loaded entry
      exact (fetch_instruction loaded ⟨_, bound⟩).trans (congrArg some retWord)
    have retMembership : Instr.ret .lr ∈ instructions layout := by
      rw [← retWord]
      exact List.getElem_mem _
    have seen : observe t3 (.ret .lr) =
        eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1 + 1 + 1) := by
      cases v6 <;> exact congrArg (fun addr => (addr, [])) p3
    rw [← seen]
    have running : t3.status = .Running := by
      change t2.status = .Running
      exact h2.running.trans entry.running
    have evaluate : (program layout base).evalInst (.ret .lr) t3 = f := rfl
    rw [← evaluate]
    exact .exec running fetchRet retMembership (by rfl)
  have trace : Retires layout (program layout base) (traceEvents base s (List.range' i 4)) t f := by
    change Retires layout (program layout base) (_ :: _ :: _ :: _ :: []) t f
    exact .next step0 (.next step1 (.next step2 (.next step3 (.done _))))
  refine ⟨f, ?_, rfl, trace⟩
  refine ⟨h2.memory, ?_, ?_, h2.running, h2.sp, ?_, h2.environment⟩
  · simpa [f, t3, Reg.lr, Reg.x0, read_write_gpr] using h2.link
  · simp [f, t3, Reg.x0, read_write_gpr]
  · intro register kept
    have notZero : 0#5 ≠ register := fun hit => kept (by simp [← hit])
    simpa only [f, t3, Reg.x0, read_setPC, read_advance, read_write_gpr, notZero,
      false_and, if_false] using h2.reg register (fun hit => kept (List.mem_cons_of_mem _ hit))

theorem setPrefix {layout : Layout} {base : Addr} {s t : State} (v6 : Bool)
    (entry : Entry layout base s) (stable : Stable s t)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * prefixSite v6))
    (swapped : t.readReg64 x10 = portStaging (addressValue s).port)
    (cleared : t.mem = clearNative s.mem (s.readReg64 .x1)) :
    ∃ f, Stable s f ∧ f.pc = base + BitVec.ofNat 64 (4 * (prefixSite v6 + 3)) ∧
      f.mem = ((clearNative s.mem (s.readReg64 .x1)).write16 (s.readReg64 .x1)
        (familyPrefix layout v6)).write16 (s.readReg64 .x1 + 2) (networkPort (addressValue s).port) ∧
      Retires layout (program layout base) (traceEvents base s (List.range' (prefixSite v6) 3)) t f := by
  let i := prefixSite v6
  let family := familyPrefix layout v6
  let t1 := (t.writeReg64 x11 (family.setWidth 64)).advancePC
  have h1 : Stable s t1 := (stable.writeReg 11 _ (by decide)).advance
  have p1 : t1.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := nextPC base _ _ pc
  have inst0 : ∀ bound : i < (instructions layout).length,
      (instructions layout)[i]'bound = Instr.moveWide .W32 .MOVZ x11 family 0 := by
    cases v6 <;> exact fun _ => rfl
  have step0 : ObservedStep layout (program layout base) t t1
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i) := by
    have bound : i < 25 := by cases v6 <;> decide
    apply onSite entry stable ⟨i, bound⟩ pc
    rw [inst0]
    exact move32 _ _ _ _
  let t2 := (t1.setMem (t1.mem.write16 (s.readReg64 .x1) family)).advancePC
  have h2 : Stable s t2 := (h1.storeMem _ (by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Memory.writeSized, family_cast] using
      nativeStore (s := s) (t := t1) 0 .H16 (family.setWidth 64) (by decide))).advance
  have p2 : t2.pc = base + BitVec.ofNat 64 (4 * (i + 1 + 1)) := nextPC base _ _ p1
  have inst1 : ∀ bound : i + 1 < (instructions layout).length,
      (instructions layout)[i + 1]'bound = Instr.str .H16 x11 (.Offset .x1 0) := by
    cases v6 <;> exact fun _ => rfl
  have step1 : ObservedStep layout (program layout base) t1 t2
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1)) := by
    have bound : i + 1 < 25 := by cases v6 <;> decide
    apply onSite entry h1 ⟨i + 1, bound⟩ p1
    rw [inst1]
    have grant : t1.mem.canWrite (t1.readReg64 .x1 + 0#64) MemWidth.H16.bytes = true := by
      rw [h1.native]
      exact h1.nativeGrant entry 0 2 (by decide)
    have value : t1.readReg64 x11 = family.setWidth 64 := by simp [t1, x11, read_write_gpr]
    simpa only [t2, value, h1.native, Memory.writeSized, BitVec.truncate, family_cast, show (0 : Addr) = 0#64 from rfl, BitVec.add_zero] using
      store (program layout base) t1 .H16 x11 .x1 0 (by decide) grant
  let t3 := (t2.setMem (t2.mem.write16 (s.readReg64 .x1 + 2) (networkPort (addressValue s).port))).advancePC
  have h3 : Stable s t3 := (h2.storeMem _ (by
    simpa only [Memory.writeSized, BitVec.truncate, swapPort_low] using
      nativeStore (s := s) (t := t2) 2 .H16 (portStaging (addressValue s).port) (by decide))).advance
  have p3 : t3.pc = base + BitVec.ofNat 64 (4 * (i + 1 + 1 + 1)) := nextPC base _ _ p2
  have inst2 : ∀ bound : i + 1 + 1 < (instructions layout).length,
      (instructions layout)[i + 1 + 1]'bound = Instr.str .H16 x10 (.Offset .x1 2) := by
    cases v6 <;> exact fun _ => rfl
  have step2 : ObservedStep layout (program layout base) t2 t3
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (i + 1 + 1)) := by
    have bound : i + 1 + 1 < 25 := by cases v6 <;> decide
    apply onSite entry h2 ⟨i + 1 + 1, bound⟩ p2
    rw [inst2]
    have grant : t2.mem.canWrite (t2.readReg64 .x1 + 2#64) MemWidth.H16.bytes = true := by
      rw [h2.native]
      exact h2.nativeGrant entry 2 2 (by decide)
    have value : t2.readReg64 x10 = portStaging (addressValue s).port := by
      simpa [t2, t1, x10, x11, read_write_gpr] using swapped
    simpa only [value, h2.native, Memory.writeSized, BitVec.truncate, swapPort_low] using
      store (program layout base) t2 .H16 x10 .x1 2 (by decide) grant
  refine ⟨t3, h3, p3, ?_, .next step0 (.next step1 (.next step2 (.done _)))⟩
  change ((t.mem.write16 _ _).write16 _ _) = _
  rw [cleared]

theorem copyIPv4 {layout : Layout} {base : Addr} {s t : State}
    (entry : Entry layout base s) (stable : Stable s t)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * 10)) :
    ∃ f, Stable s f ∧ f.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      f.mem = t.mem.write32 (s.readReg64 .x1 + 4) ((addressValue s).lowIP.setWidth 32) ∧
      Retires layout (program layout base) (traceEvents base s (List.range' 10 2)) t f := by
  let ip := (addressValue s).lowIP
  let t1 := (t.writeReg64 x11 ((ip.setWidth 32).setWidth 64)).advancePC
  have h1 : Stable s t1 := (stable.writeReg 11 _ (by decide)).advance
  have p1 : t1.pc = base + BitVec.ofNat 64 (4 * 11) := nextPC base _ 10 pc
  have step0 : ObservedStep layout (program layout base) t t1
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 10) := by
    apply onSite entry stable 10 pc
    have grant : t.mem.canRead (t.readReg64 .x0 + 16) 4 = true := by
      rw [stable.input]
      exact stable.readGrant entry 16 4 (by decide)
    have value : t.mem.read32 (s.readReg64 .x0 + (16 : Addr)) = ip.setWidth 32 :=
      (stable.readHalfWord entry).trans (narrow32 s.mem (s.readReg64 .x0 + 16)).symm
    change (program layout base).evalInst (.ldr .W32 .W32 false x11 (.Offset .x0 16)) t = t1
    simpa only [t1, stable.input, value] using load32 (program layout base) t x11 16 grant
  let f := (t1.setMem (t1.mem.write32 (s.readReg64 .x1 + 4) (ip.setWidth 32))).advancePC
  have frame : Frame t1.mem f.mem (OutputBytes s) := by
    simpa only [f, Memory.writeSized, BitVec.truncate] using nativeStore (s := s) (t := t1) 4 .W32 ip (by decide)
  have step1 : ObservedStep layout (program layout base) t1 f
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 11) := by
    apply onSite entry h1 11 p1
    have grant : t1.mem.canWrite (t1.readReg64 .x1 + 4) 4 = true := by
      rw [h1.native]
      exact h1.nativeGrant entry 4 4 (by decide)
    have value : t1.readReg64 x11 = (ip.setWidth 32).setWidth 64 := by simp [t1, x11, read_write_gpr]
    change (program layout base).evalInst (.str .W32 x11 (.Offset .x1 4)) t1 = f
    simpa only [f, value, h1.native, Memory.writeSized, BitVec.truncate, read_cast] using
      store (program layout base) t1 .W32 x11 .x1 4 (by decide) grant
  exact ⟨f, (h1.storeMem _ frame).advance, nextPC base _ 11 p1, rfl, .next step0 (.next step1 (.done _))⟩

theorem copyIPv6 {layout : Layout} {base : Addr} {s t : State}
    (entry : Entry layout base s) (stable : Stable s t)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * 19)) :
    ∃ f, Stable s f ∧ f.pc = base + BitVec.ofNat 64 (4 * 21) ∧
      f.mem = (t.mem.write64 (s.readReg64 .x1 + 8) (addressValue s).lowIP).write64
        (s.readReg64 .x1 + 16) (addressValue s).highIP ∧
      Retires layout (program layout base) (traceEvents base s (List.range' 19 2)) t f := by
  let ip := addressValue s
  let t1 := ((t.writeReg64 x11 ip.lowIP).writeReg64 x12 ip.highIP).advancePC
  have h1 : Stable s t1 := ((stable.writeReg 11 _ (by decide)).writeReg 12 _ (by decide)).advance
  have p1 : t1.pc = base + BitVec.ofNat 64 (4 * 20) := nextPC base _ 19 pc
  have sum : (16 : Addr) + 8 = 24 := rfl
  have step0 : ObservedStep layout (program layout base) t t1
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 19) := by
    apply onSite entry stable 19 pc
    have first : t.mem.canRead (t.readReg64 .x0 + 16) 8 = true := by
      rw [stable.input]
      exact stable.readGrant entry 16 8 (by decide)
    have second : t.mem.canRead (t.readReg64 .x0 + 16 + 8) 8 = true := by
      rw [stable.input, BitVec.add_assoc, sum]
      exact stable.readGrant entry 24 8 (by decide)
    have low : t.mem.read64 (s.readReg64 .x0 + 16) = ip.lowIP := stable.readWord entry 16 (by decide)
    have high : t.mem.read64 (s.readReg64 .x0 + 24) = ip.highIP := stable.readWord entry 24 (by decide)
    change (program layout base).evalInst (.ldp .W64 false x11 x12 (.Offset .x0 16)) t = t1
    simpa only [t1, stable.input, BitVec.add_assoc, sum, low, high] using
      loadPair (program layout base) t x11 x12 16 first second
  let f := (t1.setMem ((t1.mem.write64 (s.readReg64 .x1 + 8) ip.lowIP).write64
    (s.readReg64 .x1 + 16) ip.highIP)).advancePC
  have sum : (8 : Addr) + 8 = 16 := rfl
  have frame : Frame t1.mem f.mem (OutputBytes s) := by
    simpa only [f, BitVec.add_assoc, sum] using pairNative (s := s) (t := t1) 8 ip.lowIP ip.highIP (by decide)
  have step1 : ObservedStep layout (program layout base) t1 f
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 20) := by
    apply onSite entry h1 20 p1
    have first : t1.mem.canWrite (t1.readReg64 .x1 + 8) 8 = true := by
      rw [h1.native]
      exact h1.nativeGrant entry 8 8 (by decide)
    have second : t1.mem.canWrite (t1.readReg64 .x1 + 8 + 8) 8 = true := by
      rw [h1.native, BitVec.add_assoc, sum]
      exact h1.nativeGrant entry 16 8 (by decide)
    have low : t1.readReg64 x11 = ip.lowIP := by simp [t1, x11, x12, read_write_gpr]
    have high : t1.readReg64 x12 = ip.highIP := by simp [t1, x11, x12, read_write_gpr]
    change (program layout base).evalInst (.stp .W64 x11 x12 (.Offset .x1 8)) t1 = f
    simpa only [f, low, high, h1.native, BitVec.add_assoc, sum] using
      storePair (program layout base) t1 x11 x12 8 first second
  exact ⟨f, (h1.storeMem _ frame).advance, nextPC base _ 20 p1, rfl, .next step0 (.next step1 (.done _))⟩

theorem invoke {layout : Layout} {base : Addr} {s : State} (entry : Entry layout base s) :
    ∃ f, Result s f ∧ f.mem = referenceMemory layout s ∧
      Retires layout (program layout base) (callTrace base s) s f := by
  obtain ⟨t, stable, clear, port, pc, pre⟩ := prepare entry
  cases selected : isIPv6 s with
  | false =>
    obtain ⟨u, hu, pu, mu, tu⟩ := setPrefix false entry stable (by simpa only [selected, Bool.false_eq_true, if_false] using pc) port clear
    obtain ⟨v, hv, pv, mv, tv⟩ := copyIPv4 entry hu pu
    obtain ⟨f, hf, mf, tf⟩ := commitAddress false entry hv pv
    refine ⟨f, hf, ?_, ?_⟩
    · have selector : ((addressValue s).family == 6) = false := selected
      simp only [referenceMemory, nativeBuffer, resultLength, selector, Bool.false_eq_true, if_false,
        mf, mv, mu]
    · have trace := ((pre.append tu).append tv).append tf
      rw [callTrace, selected]
      exact trace
  | true =>
    obtain ⟨u, hu, pu, mu, tu⟩ := setPrefix true entry stable (by simpa only [selected, if_true] using pc) port clear
    obtain ⟨v, hv, pv, mv, tv⟩ := copyIPv6 entry hu pu
    obtain ⟨f, hf, mf, tf⟩ := commitAddress true entry hv pv
    refine ⟨f, hf, ?_, ?_⟩
    · have selector : ((addressValue s).family == 6) = true := selected
      simp only [referenceMemory, nativeBuffer, resultLength, selector, if_true, mf, mv, mu]
    · have trace := ((pre.append tu).append tv).append tf
      rw [callTrace, selected]
      exact trace

end Libp2p.ShellSockaddr.ARM64
