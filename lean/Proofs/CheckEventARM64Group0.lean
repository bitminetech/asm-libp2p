import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

theorem advanceBlock0 (_e : Boundary c s) : Advances c s (.g0) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+8 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x1 = c.a.bound ∧ t.readReg64 .x2 = c.a.state := h.values
  rcases _regs with ⟨rev,rextent,rstate⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem0 := h.fixed.inputs.extent
  have can0 := h.fixed.reads (c.a.bound) (.inr (.inl rfl))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rextent rstate mem0 can0
  let path : List (Fin 314) := [2, 3, 4]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+8,[.read (c.a.bound) 8]), (c.base+12,[]), (c.base+16,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rextent,rstate,mem0,can0]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g0)) u := by
    change Segment c.base t [(c.base+8,[.read (c.a.bound) 8]), (c.base+12,[]), (c.base+16,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.extent < 16#64 then .bad else .g2)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rextent,rstate,mem0,can0,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock2 (_e : Boundary c s) : Advances c s (.g2) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+20 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.extent := h.values
  rcases _regs with ⟨rev,rstate,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem2 := h.fixed.inputs.owns2_2  _seen _safe
  have can2 := h.fixed.reads (c.a.input + word 0) (.inr (.inr (.inl ⟨0, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rv mem2 can2
  let path : List (Fin 314) := [5, 6, 7]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+20,[.read (c.a.input + word 0) 8]), (c.base+24,[]), (c.base+28,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rv,mem2,can2]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g2)) u := by
    change Segment c.base t [(c.base+20,[.read (c.a.input + word 0) 8]), (c.base+24,[]), (c.base+28,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.extent < c.a.q.event 0 then .bad else .g4)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rv,mem2,can2,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock4 (_e : Boundary c s) : Advances c s (.g4) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+32 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz
  let path : List (Fin 314) := [8, 9]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+32,[]), (c.base+36,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g4)) u := by
    change Segment c.base t [(c.base+32,[]), (c.base+36,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 24#64 then .bad else .g5)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock5 (_e : Boundary c s) : Advances c s (.g5) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+40 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz
  let path : List (Fin 314) := [10, 11, 12]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+40,[]), (c.base+44,[]), (c.base+48,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g5)) u := by
    change Segment c.base t [(c.base+40,[]), (c.base+44,[]), (c.base+48,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 &&& 7#64) ≠ 0#64 then .bad else .g7)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock7 (_e : Boundary c s) : Advances c s (.g7) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+52 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem7 := h.fixed.inputs.owns7_7  _seen _safe
  have can7 := h.fixed.reads (c.a.input + word 8) (.inr (.inr (.inl ⟨8, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz mem7 can7
  let path : List (Fin 314) := [13]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+52,[.read (c.a.input + word 8) 8])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,mem7,can7]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g7)) u := by
    change Segment c.base t [(c.base+52,[.read (c.a.input + word 8) 8])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.g9)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,mem7,can7]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock9 (_e : Boundary c s) : Advances c s (.g9) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+56 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [14, 15]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+56,[]), (c.base+60,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g9)) u := by
    change Segment c.base t [(c.base+56,[]), (c.base+60,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 1#64 then .g13 else .g10)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock10 (_e : Boundary c s) : Advances c s (.g10) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+64 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz
  let path : List (Fin 314) := [16, 17]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+64,[]), (c.base+68,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g10)) u := by
    change Segment c.base t [(c.base+64,[]), (c.base+68,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 56#64 then .bad else .g11)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock11 (_e : Boundary c s) : Advances c s (.g11) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+72 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev
  let path : List (Fin 314) := [18]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+72,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g11)) u := by
    change Segment c.base t [(c.base+72,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.address)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock13 (_e : Boundary c s) : Advances c s (.g13) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+76 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [19, 20]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+76,[]), (c.base+80,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g13)) u := by
    change Segment c.base t [(c.base+76,[]), (c.base+80,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 2#64 then .g16 else .g14)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock14 (_e : Boundary c s) : Advances c s (.g14) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+84 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [21]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+84,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g14)) u := by
    change Segment c.base t [(c.base+84,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock16 (_e : Boundary c s) : Advances c s (.g16) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+88 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [22, 23]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+88,[]), (c.base+92,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g16)) u := by
    change Segment c.base t [(c.base+88,[]), (c.base+92,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 3#64 then .g20 else .g17)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])


end Libp2p.CheckEvent.ARM64
