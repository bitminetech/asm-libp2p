import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

theorem advanceBlock203 (_e : Boundary c s) : Advances c s (.g203) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1112 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem203 := h.fixed.inputs.owns203_203  _seen _safe
  have can203 := h.fixed.reads (c.a.input + word 32) (.inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz mem203 can203
  let path : List (Fin 314) := [278, 279, 280]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1112,[.read (c.a.input + word 32) 8]), (c.base+1116,[]), (c.base+1120,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz,mem203,can203]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g203)) u := by
    change Segment c.base t [(c.base+1112,[.read (c.a.input + word 32) 8]), (c.base+1116,[]), (c.base+1120,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 < 1#64 then .bad else .g205)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem203,can203,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock205 (_e : Boundary c s) : Advances c s (.g205) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1124 := h.pc
  have _regs : t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32 := h.values
  rcases _regs with ⟨rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rsz rv
  let path : List (Fin 314) := [281, 282]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1124,[]), (c.base+1128,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rsz,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g205)) u := by
    change Segment c.base t [(c.base+1124,[]), (c.base+1128,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 ≥ 257#64 then .bad else .g206)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock206 (_e : Boundary c s) : Advances c s (.g206) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1132 := h.pc
  have _regs : t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32 := h.values
  rcases _regs with ⟨rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rsz rv
  let path : List (Fin 314) := [283, 284, 285]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1132,[]), (c.base+1136,[]), (c.base+1140,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rsz,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g206)) u := by
    change Segment c.base t [(c.base+1132,[]), (c.base+1136,[]), (c.base+1140,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 40#64) < c.a.q.event 32 then .bad else .g208)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock208 (_e : Boundary c s) : Advances c s (.g208) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1144 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [286]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1144,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g208)) u := by
    change Segment c.base t [(c.base+1144,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock210 (_e : Boundary c s) : Advances c s (.g210) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1148 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [287, 288]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1148,[]), (c.base+1152,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g210)) u := by
    change Segment c.base t [(c.base+1148,[]), (c.base+1152,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 24#64 then .bad else .g211)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock211 (_e : Boundary c s) : Advances c s (.g211) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1156 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz
  let path : List (Fin 314) := [289, 290]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1156,[]), (c.base+1160,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g211)) u := by
    change Segment c.base t [(c.base+1156,[]), (c.base+1160,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 64#64 then .bad else .g212)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock212 (_e : Boundary c s) : Advances c s (.g212) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1164 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem212 := h.fixed.inputs.owns212_212  _seen _safe
  have can212 := h.fixed.reads (c.a.state + word 1520) (.inr (.inr (.inr ⟨1520, by decide, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz mem212 can212
  let path : List (Fin 314) := [291, 292, 293]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1164,[.read (c.a.state + word 1520) 8]), (c.base+1168,[]), (c.base+1172,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,mem212,can212]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g212)) u := by
    change Segment c.base t [(c.base+1164,[.read (c.a.state + word 1520) 8]), (c.base+1168,[]), (c.base+1172,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 1520 = 0#64 then .bad else .g214)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,mem212,can212,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock214 (_e : Boundary c s) : Advances c s (.g214) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1176 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz
  let path : List (Fin 314) := [294, 295, 296, 297]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1176,[]), (c.base+1180,[]), (c.base+1184,[]), (c.base+1188,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g214)) u := by
    change Segment c.base t [(c.base+1176,[]), (c.base+1180,[]), (c.base+1184,[]), (c.base+1188,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 ≥ 65601#64 then .bad else .g215)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock215 (_e : Boundary c s) : Advances c s (.g215) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1192 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem215 := h.fixed.inputs.owns215_215  _seen _safe
  have can215 := h.fixed.reads (c.a.input + word 56) (.inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz mem215 can215
  let path : List (Fin 314) := [298, 299, 300, 301]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1192,[.read (c.a.input + word 56) 8]), (c.base+1196,[]), (c.base+1200,[]), (c.base+1204,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz,mem215,can215]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g215)) u := by
    change Segment c.base t [(c.base+1192,[.read (c.a.input + word 56) 8]), (c.base+1196,[]), (c.base+1200,[]), (c.base+1204,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 ≥ 65536#64 then .bad else .g217)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem215,can215,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock217 (_e : Boundary c s) : Advances c s (.g217) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1208 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz rv
  let path : List (Fin 314) := [302, 303, 304]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1208,[]), (c.base+1212,[]), (c.base+1216,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g217)) u := by
    change Segment c.base t [(c.base+1208,[]), (c.base+1212,[]), (c.base+1216,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 64#64) < c.a.q.event 56 then .bad else .g219)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock219 (_e : Boundary c s) : Advances c s (.g219) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+1220 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev
  let path : List (Fin 314) := [305]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+1220,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g219)) u := by
    change Segment c.base t [(c.base+1220,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.address)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])


end Libp2p.CheckEvent.ARM64
