import Requirements.KeepOutboundARM64Equal
import Proofs.KeepOutboundARM64Ranges

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open ListOutbound.ARM64 (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch write64_commute_patch write8_allPerm write8_commute)



set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3600000

theorem data_agree (s : State) (p a : Address) (n : Nat) (b : BitVec 8)
    (avoid : ¬ Span p n a) : Agree (patchState s a b).mem s.mem p n := by
  intro q member
  have other : q ≠ a := fun eq => avoid (eq ▸ member)
  simp [patchState, State.setMem, Memory.write8, other]

theorem fetch_patch {base : Address} {s : State} {a : Address} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree := data_agree s s.pc a 4 b away
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

theorem address_patch (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by
  cases mode <;> rfl

theorem aligned_patch (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    checkAddrSPAligned (patchState s a b) mode = checkAddrSPAligned s mode := by
  cases mode <;> rfl

theorem observe_patch (s : State) (a : Address) (b : BitVec 8) (inst : Instr) :
    observe (patchState s a b) inst = observe s inst := by
  cases inst <;> try rfl
  all_goals simp only [observe, ListOutbound.ARM64.observe, address_patch]; try rfl

theorem read_patch (s : State) (p a : Address) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    (patchState s a b).mem.read64 p = s.mem.read64 p :=
  (data_agree s p a 8 b away).read64

theorem read_permission (s : State) (p a : Address) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    (patchState s a b).mem.canRead p 8 = s.mem.canRead p 8 :=
  (data_agree s p a 8 b away).canRead

theorem write_permission (s : State) (p a : Address) (b : BitVec 8) :
    (patchState s a b).mem.canWrite p 8 = s.mem.canWrite p 8 :=
  (write8_allPerm _ _ _ _ _ _)

theorem write_patch (m : Memory) (p a value : Address) (byte : BitVec 8)
    (away : ¬ Span p 8 a) :
    (m.write8 a byte).write64 p value = (m.write64 p value).write8 a byte :=
  write64_commute_patch _ _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq⟩)

theorem ldp_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r1 r2 : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.ldp .W64 false r1 r2 mode)) a) :
    (program base).evalInst (.ldp .W64 false r1 r2 mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false r1 r2 mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 16 a := safe.2 ⟨ea,16,false⟩ (by simp [observe,pairBytes,evaluated])
  have avoid0 : ¬ Span ea 8 a := by
    rintro ⟨i,hi,eq⟩;exact avoid ⟨i,by omega,eq⟩
  have avoid1 : ¬ Span (ea + 8#64) 8 a := by
    rintro ⟨i,hi,eq⟩;exact avoid ⟨8+i,by omega,by rw [eq,BitVec.ofNat_add,BitVec.add_assoc]⟩
  simp only [Program.evalInst, execInstWithSvc, execLdp, same, evaluated,
    aligned_patch, MemWidth.bytes, Memory.readSized,
    read_permission s ea a b avoid0, read_permission s (ea + 8#64) a b avoid1,
    read_patch s ea a b avoid0, read_patch s (ea + 8#64) a b avoid1, Bool.false_eq_true, if_false]
  split
  · rfl
  · split
    · rfl
    · cases wb with
      | none => cases r1 <;> cases r2 <;> rfl
      | some pair => obtain ⟨reg, address⟩ := pair; cases reg <;> cases r1 <;> cases r2 <;> rfl

theorem register_patch (s : State) (a : Address) (b : BitVec 8) (reg : Reg) :
    (patchState s a b).readReg64 reg = s.readReg64 reg := by
  cases reg <;> rfl

theorem stp_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r1 r2 : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.stp .W64 r1 r2 mode)) a) :
    (program base).evalInst (.stp .W64 r1 r2 mode) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 r1 r2 mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 16 a := safe.2 ⟨ea,16,true⟩ (by simp [observe,pairBytes,evaluated])
  have avoid0 : ¬ Span ea 8 a := by
    rintro ⟨i,hi,eq⟩;exact avoid ⟨i,by omega,eq⟩
  have avoid1 : ¬ Span (ea + 8#64) 8 a := by
    rintro ⟨i,hi,eq⟩;exact avoid ⟨8+i,by omega,by rw [eq,BitVec.ofNat_add,BitVec.add_assoc]⟩
  simp only [Program.evalInst, execInstWithSvc, execStp, same, evaluated,
    aligned_patch, MemWidth.bytes, Memory.writeSized, write_permission, register_patch]
  split
  · rfl
  · split
    · rfl
    · have mem :
          (((patchState s a b).mem.write64 ea (s.readReg64 r1)).write64 (ea + 8#64)
            (s.readReg64 r2)) =
          (((s.mem.write64 ea (s.readReg64 r1)).write64 (ea + 8#64)
            (s.readReg64 r2)).write8 a b) := by
          change (((s.mem.write8 a b).write64 ea _).write64 (ea + 8#64) _) = _
          rw [write_patch _ ea a _ b avoid0, write_patch _ (ea + 8#64) a _ b avoid1]
      cases wb with
      | none =>
        change (s.setMem (((patchState s a b).mem.write64 ea _).write64 (ea + 8#64) _)).advancePC = _
        rw [mem]
        rfl
      | some pair =>
        obtain ⟨reg, address⟩ := pair
        change ((s.setMem (((patchState s a b).mem.write64 ea _).write64 (ea + 8#64) _)).writeReg64 reg address).advancePC = _
        rw [mem]
        cases reg <;> rfl

theorem ldr_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.ldr .W64 .X64 false r mode)) a) :
    (program base).evalInst (.ldr .W64 .X64 false r mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 8 a := safe.2 ⟨ea,8,false⟩ (by simp [observe,ListOutbound.ARM64.observe,evaluated])
  simp only [Program.evalInst, execInstWithSvc, execLdr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.readSized, read_permission s ea a b avoid, read_patch s ea a b avoid]
  split
  · rfl
  · split
    · rfl
    · cases wb with
      | none => cases r <;> rfl
      | some pair => obtain ⟨reg, address⟩ := pair; cases reg <;> cases r <;> rfl

theorem str_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.str .X64 r mode)) a) :
    (program base).evalInst (.str .X64 r mode) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 8 a := safe.2 ⟨ea,8,true⟩ (by simp [observe,ListOutbound.ARM64.observe,evaluated])
  simp only [Program.evalInst, execInstWithSvc, execStr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.writeSized, write_permission, register_patch]
  split
  · rfl
  · split
    · rfl
    · have mem : (patchState s a b).mem.write64 ea (s.readReg64 r) =
          (s.mem.write64 ea (s.readReg64 r)).write8 a b := write_patch _ _ _ _ _ avoid
      cases wb with
      | none =>
        change (s.setMem ((patchState s a b).mem.write64 ea _)).advancePC = _
        rw [mem]
        rfl
      | some pair =>
        obtain ⟨reg, address⟩ := pair
        change ((s.setMem ((patchState s a b).mem.write64 ea _)).writeReg64 reg address).advancePC = _
        rw [mem]
        cases reg <;> rfl


theorem ldr32_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.ldr .W32 .W32 false r mode)) a) :
    (program base).evalInst (.ldr .W32 .W32 false r mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W32 .W32 false r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 4 a := safe.2 ⟨ea,4,false⟩ (by simp [observe,ListOutbound.ARM64.observe,evaluated])
  simp only [Program.evalInst, execInstWithSvc, execLdr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.readSized, (data_agree s ea a 4 b avoid).canRead, (data_agree s ea a 4 b avoid).read32]
  split
  · rfl
  · split
    · rfl
    · cases wb with
      | none => cases r <;> rfl
      | some pair => obtain ⟨reg, address⟩ := pair; cases reg <;> cases r <;> rfl

private theorem write32_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 32) (b : BitVec 8)
    (apart : ∀ i : Fin 4, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write32 p v = (m.write32 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  simp only [Memory.write32, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1,
    write8_commute _ a (p + 2#64) b _ h2,
    write8_commute _ a (p + 3#64) b _ h3]

theorem write_permission32 (s : State) (p a : Address) (b : BitVec 8) :
    (patchState s a b).mem.canWrite p 4 = s.mem.canWrite p 4 :=
  (write8_allPerm _ _ _ _ _ _)

theorem str32_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observe s (.str .W32 r mode)) a) :
    (program base).evalInst (.str .W32 r mode) (patchState s a b) =
      patchState ((program base).evalInst (.str .W32 r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 4 a := safe.2 ⟨ea,4,true⟩ (by simp [observe,ListOutbound.ARM64.observe,evaluated])
  simp only [Program.evalInst, execInstWithSvc, execStr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.writeSized, write_permission32, register_patch]
  split
  · rfl
  · split
    · rfl
    · have mem : (patchState s a b).mem.write32 ea ((s.readReg64 r).setWidth 32) =
          (s.mem.write32 ea ((s.readReg64 r).setWidth 32)).write8 a b := write32_commute_patch _ _ _ _ _ (fun i eq => avoid ⟨i.val,i.isLt,eq⟩)
      cases wb with
      | none =>
        change (s.setMem ((patchState s a b).mem.write32 ea _)).advancePC = _
        rw [mem]
        rfl
      | some pair =>
        obtain ⟨reg, address⟩ := pair
        change ((s.setMem ((patchState s a b).mem.write32 ea _)).writeReg64 reg address).advancePC = _
        rw [mem]
        cases reg <;> rfl

end Libp2p.KeepOutbound.ARM64
