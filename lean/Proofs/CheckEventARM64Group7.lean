import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

theorem advanceBlock130 (_e : Boundary c s) : Advances c s (.g130) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+696 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [174, 175]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+696,[]), (c.base+700,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g130)) u := by
    change Segment c.base t [(c.base+696,[]), (c.base+700,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 17#64 then .g137 else .g131)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock131 (_e : Boundary c s) : Advances c s (.g131) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+704 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz
  let path : List (Fin 314) := [176, 177]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+704,[]), (c.base+708,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g131)) u := by
    change Segment c.base t [(c.base+704,[]), (c.base+708,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 32#64 then .bad else .g132)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock132 (_e : Boundary c s) : Advances c s (.g132) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+712 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem132 := h.fixed.inputs.owns132_132  _seen _safe
  have can132 := h.fixed.reads (c.a.input + word 24) (.inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev mem132 can132
  let path : List (Fin 314) := [178, 179, 180]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+712,[.read (c.a.input + word 24) 8]), (c.base+716,[]), (c.base+720,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,mem132,can132]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g132)) u := by
    change Segment c.base t [(c.base+712,[.read (c.a.input + word 24) 8]), (c.base+716,[]), (c.base+720,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 < 1#64 then .bad else .g134)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,mem132,can132,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock134 (_e : Boundary c s) : Advances c s (.g134) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+724 := h.pc
  have _regs : t.readReg64 .x5 = c.a.q.event 24 := h.values
  have rv := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rv
  let path : List (Fin 314) := [181, 182]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+724,[]), (c.base+728,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g134)) u := by
    change Segment c.base t [(c.base+724,[]), (c.base+728,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 ≥ 4#64 then .bad else .g135)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock135 (_e : Boundary c s) : Advances c s (.g135) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+732 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [183]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+732,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g135)) u := by
    change Segment c.base t [(c.base+732,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock137 (_e : Boundary c s) : Advances c s (.g137) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+736 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [184, 185]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+736,[]), (c.base+740,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g137)) u := by
    change Segment c.base t [(c.base+736,[]), (c.base+740,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 18#64 then .g141 else .g138)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock138 (_e : Boundary c s) : Advances c s (.g138) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+744 := h.pc
  have _regs : t.readReg64 .x3 = c.a.q.event 0 := h.values
  have rsz := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rsz
  let path : List (Fin 314) := [186, 187]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+744,[]), (c.base+748,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g138)) u := by
    change Segment c.base t [(c.base+744,[]), (c.base+748,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 32#64 then .bad else .g139)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock139 (_e : Boundary c s) : Advances c s (.g139) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+752 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [188]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+752,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g139)) u := by
    change Segment c.base t [(c.base+752,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock141 (_e : Boundary c s) : Advances c s (.g141) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+756 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [189, 190]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+756,[]), (c.base+760,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g141)) u := by
    change Segment c.base t [(c.base+756,[]), (c.base+760,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 19#64 then .g150 else .g142)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock142 (_e : Boundary c s) : Advances c s (.g142) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+764 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz
  let path : List (Fin 314) := [191, 192]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+764,[]), (c.base+768,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g142)) u := by
    change Segment c.base t [(c.base+764,[]), (c.base+768,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 160#64 then .bad else .g143)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock143 (_e : Boundary c s) : Advances c s (.g143) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+772 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem143 := h.fixed.inputs.owns143_143  _seen _safe
  have can143 := h.fixed.reads (c.a.input + word 16) (.inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz mem143 can143
  let path : List (Fin 314) := [193, 194, 195]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+772,[.read (c.a.input + word 16) 8]), (c.base+776,[]), (c.base+780,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz,mem143,can143]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g143)) u := by
    change Segment c.base t [(c.base+772,[.read (c.a.input + word 16) 8]), (c.base+776,[]), (c.base+780,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 16 < 1#64 then .bad else .g145)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem143,can143,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])


end Libp2p.CheckEvent.ARM64
