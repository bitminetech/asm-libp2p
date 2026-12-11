import Proofs.ShellSockaddrARM64Path

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags)
open Libp2p.ShellRoom.ARM64 (read_write_gpr read_advance read_flags read_setPC read_setMem)

private theorem obs (base : Addr) (s t : State) (layout : Layout) (h : Stable s t) (i : Fin 25)
    (atPC : t.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    observe t ((instructions layout)[i.val]'i.isLt) =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val := by
  rcases i with ⟨i, bound⟩
  have listed : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [observe, instructions, eventAt, evalAddrMode, atPC,
      h.input, h.native, h.length, BitVec.add_assoc]

private theorem granted (layout : Layout) (base : Addr) (s t : State) (e : Entry layout base s)
    (h : Stable s t) (i : Fin 25) (atPC : t.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    accessGranted t ((instructions layout)[i.val]'i.isLt) := by
  unfold accessGranted
  rw [obs base s t layout h i atPC]
  rcases i with ⟨i, bound⟩
  have listed : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eventAt]
  all_goals
    first
    | simpa only [BitVec.add_zero] using h.readGrant e 0 8 (by decide)
    | exact h.readGrant e 8 8 (by decide)
    | exact h.readGrant e 16 4 (by decide)
    | exact ⟨h.readGrant e 16 8 (by decide), h.readGrant e 24 8 (by decide)⟩
    | exact ⟨by simpa only [BitVec.add_zero] using h.nativeGrant e 0 8 (by decide), h.nativeGrant e 8 8 (by decide)⟩
    | exact ⟨h.nativeGrant e 16 8 (by decide), h.nativeGrant e 24 8 (by decide)⟩
    | exact ⟨h.nativeGrant e 8 8 (by decide), h.nativeGrant e 16 8 (by decide)⟩
    | simpa only [BitVec.add_zero] using h.nativeGrant e 0 2 (by decide)
    | exact h.nativeGrant e 2 2 (by decide)
    | exact h.nativeGrant e 4 4 (by decide)
    | exact h.lengthGrant e

theorem onSite {layout : Layout} {base : Addr} {s t u : State}
    (e : Entry layout base s) (h : Stable s t) (i : Fin 25)
    (atPC : t.pc = base + BitVec.ofNat 64 (4 * i.val))
    (value : (program layout base).evalInst ((instructions layout)[i.val]'i.isLt) t = u) :
    ObservedStep layout (program layout base) t u
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val) := by
  apply observedStep e h i.val i.isLt atPC <;> rw [getElem!_pos (instructions layout) i.val i.isLt]
  · exact granted layout base s t e h i atPC
  · exact value
  · exact obs base s t layout h i atPC


theorem nextPC (base : Addr) (s : State) (i : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    s.advancePC.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  change s.pc + 4 = _
  rw [pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem prepare {layout : Layout} {base : Addr} {s : State} (e : Entry layout base s) :
    ∃ t, Stable s t ∧ t.mem = clearNative s.mem (s.readReg64 .x1) ∧
      t.readReg64 x10 = portStaging (addressValue s).port ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if isIPv6 s then 16 else 7)) ∧
      Retires layout (program layout base) (traceEvents base s (List.range 7)) s t := by
  let a := addressValue s
  let out := s.readReg64 .x1
  let t1 := (s.writeReg64 x9 a.family).advancePC
  have h1 : Stable s t1 := ((Stable.refl s).writeReg 9 _ (by decide)).advance
  have p0 : s.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using e.pc
  have p1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := nextPC base _ 0 p0
  have step0 : ObservedStep layout (program layout base) s t1 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 0) := by
    apply onSite e (Stable.refl s) 0 p0
    simpa [t1, a, addressValue] using load64 (program layout base) s x9 0 ((Stable.refl s).readGrant e 0 8 (by decide))
  let t2 := (t1.writeReg64 x10 a.port).advancePC
  have h2 : Stable s t2 := (h1.writeReg 10 _ (by decide)).advance
  have p2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := nextPC base _ 1 p1
  have step1 : ObservedStep layout (program layout base) t1 t2 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 1) := by
    apply onSite e h1 1 p1
    have grant : t1.mem.canRead (t1.readReg64 .x0 + 8) 8 = true := h1.readGrant e 8 8 (by decide)
    exact load64 (program layout base) t1 x10 8 grant
  let t3 := (t2.writeReg64 x10 (portStaging a.port)).advancePC
  have h3 : Stable s t3 := (h2.writeReg 10 _ (by decide)).advance
  have p3 : t3.pc = base + BitVec.ofNat 64 (4 * 3) := nextPC base _ 2 p2
  have step2 : ObservedStep layout (program layout base) t2 t3 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 2) := by
    apply onSite e h2 2 p2
    simpa [t3, t2, x10, read_write_gpr] using swapPort (program layout base) t2
  let t4 := (t3.setMem ((t3.mem.write64 out 0).write64 (out + 8) 0)).advancePC
  have h4 : Stable s t4 := (h3.storeMem _ (by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pairNative (s := s) (t := t3) 0 0 0 (by decide))).advance
  have p4 : t4.pc = base + BitVec.ofNat 64 (4 * 4) := nextPC base _ 3 p3
  have step3 : ObservedStep layout (program layout base) t3 t4 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 3) := by
    apply onSite e h3 3 p3
    have first : t3.mem.canWrite (t3.readReg64 .x1 + 0#64) 8 = true := h3.nativeGrant e 0 8 (by decide)
    have second : t3.mem.canWrite (t3.readReg64 .x1 + 0#64 + 8) 8 = true := by
      simpa only [h3.native, BitVec.add_zero] using h3.nativeGrant e 8 8 (by decide)
    simpa [t4, out, h3.native] using storePair (program layout base) t3 .xzr .xzr 0 first second
  let t5 := (t4.setMem ((t4.mem.write64 (out + 16) 0).write64 (out + 24) 0)).advancePC
  have h5 : Stable s t5 :=
    (h4.storeMem _ (by simpa only [BitVec.add_assoc] using pairNative (s := s) (t := t4) 16 0 0 (by decide))).advance
  have p5 : t5.pc = base + BitVec.ofNat 64 (4 * 5) := nextPC base _ 4 p4
  have step4 : ObservedStep layout (program layout base) t4 t5 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 4) := by
    apply onSite e h4 4 p4
    have first : t4.mem.canWrite (t4.readReg64 .x1 + 16#64) 8 = true := by
      rw [h4.native]; exact h4.nativeGrant e 16 8 (by decide)
    have second : t4.mem.canWrite (t4.readReg64 .x1 + 16#64 + 8) 8 = true := by
      rw [h4.native, BitVec.add_assoc]; exact h4.nativeGrant e 24 8 (by decide)
    simpa [t5, out, h4.native, BitVec.add_assoc] using storePair (program layout base) t4 .xzr .xzr 16 first second
  let t6 := (t5.setPState (compareFlags a.family 6)).advancePC
  have h6 : Stable s t6 := (h5.flags _).advance
  have p6 : t6.pc = base + BitVec.ofNat 64 (4 * 6) := nextPC base _ 5 p5
  have step5 : ObservedStep layout (program layout base) t5 t6 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 5) := by
    apply onSite e h5 5 p5
    have family : t5.readReg64 x9 = a.family := by
      simp [t5, t4, t3, t2, t1, x9, x10, read_write_gpr]
    simpa only [family, t6] using compare (program layout base) t5
  let t7 := if isIPv6 s then t6.setPC (t6.pc + 40) else t6.advancePC
  have h7 : Stable s t7 := by
    unfold t7
    split
    · exact h6.jump _
    · exact h6.advance
  have step6 : ObservedStep layout (program layout base) t6 t7 (eventAt base (s.readReg64 .x0) out (s.readReg64 .x2) 6) := by
    apply onSite e h6 6 p6
    change (program layout base).evalInst (.bCond .EQ 40) t6 = t7
    rw [branch]
    rw [show t6.pstate = compareFlags a.family 6 from rfl, ShellSize.ARM64.compare_zero]
    rfl
  refine ⟨t7, h7, ?_, ?_, ?_, ?_⟩
  · unfold t7
    split <;> rfl
  · unfold t7
    split <;> simp [t6, t5, t4, t3, x10, read_write_gpr, a]
  · unfold t7
    split
    · change t6.pc + 40 = _
      rw [p6, BitVec.add_assoc] <;> rfl
    · exact nextPC base _ 6 p6
  · exact .next step0 (.next step1 (.next step2 (.next step3 (.next step4 (.next step5 (.next step6 (.done _)))))))

end Libp2p.ShellSockaddr.ARM64
