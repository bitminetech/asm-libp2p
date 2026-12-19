import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

theorem advanceBlock110 (_e : Boundary c s) : Advances c s (.g110) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+588 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem110 := h.fixed.inputs.owns110_110  _seen _safe
  have can110 := h.fixed.reads (c.a.input + word 56) (.inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz mem110 can110
  let path : List (Fin 314) := [147, 148, 149]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+588,[.read (c.a.input + word 56) 8]), (c.base+592,[]), (c.base+596,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,mem110,can110]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g110)) u := by
    change Segment c.base t [(c.base+588,[.read (c.a.input + word 56) 8]), (c.base+592,[]), (c.base+596,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 < 1#64 then .bad else .g112)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,mem110,can110,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock112 (_e : Boundary c s) : Advances c s (.g112) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+600 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rv
  let path : List (Fin 314) := [150, 151]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+600,[]), (c.base+604,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g112)) u := by
    change Segment c.base t [(c.base+600,[]), (c.base+604,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 ≥ 257#64 then .bad else .g113)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock113 (_e : Boundary c s) : Advances c s (.g113) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+608 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rv
  let path : List (Fin 314) := [152, 153, 154]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+608,[]), (c.base+612,[]), (c.base+616,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g113)) u := by
    change Segment c.base t [(c.base+608,[]), (c.base+612,[]), (c.base+616,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 72#64) < c.a.q.event 56 then .bad else .g115)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock115 (_e : Boundary c s) : Advances c s (.g115) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+620 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 56 ∧ t.readReg64 .x6 = (c.a.q.event 0 - 72#64) := h.values
  rcases _regs with ⟨rev,rstate,rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem117 := h.fixed.inputs.owns115_117  _seen _safe
  have can117 := h.fixed.reads (c.a.state + word 696) (.inr (.inr (.inr ⟨696, by decide, by decide, rfl⟩)))
  have mem118 := h.fixed.inputs.owns115_118  _seen _safe
  have can118 := h.fixed.reads (c.a.input + word 64) (.inr (.inr (.inl ⟨64, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rv rroom mem117 can117 mem118 can118
  let path : List (Fin 314) := [155, 156, 157, 158, 159, 160]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+620,[]), (c.base+624,[]), (c.base+628,[.read (c.a.state + word 696) 8]), (c.base+632,[.read (c.a.input + word 64) 8]), (c.base+636,[]), (c.base+640,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rv,rroom,mem117,can117,mem118,can118]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g115)) u := by
    change Segment c.base t [(c.base+620,[]), (c.base+624,[]), (c.base+628,[.read (c.a.state + word 696) 8]), (c.base+632,[.read (c.a.input + word 64) 8]), (c.base+636,[]), (c.base+640,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 696 < c.a.q.event 64 then .bad else .g120)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rv,rroom,mem117,can117,mem118,can118,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock120 (_e : Boundary c s) : Advances c s (.g120) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+644 := h.pc
  have _regs : t.readReg64 .x5 = c.a.q.event 64 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64) := h.values
  rcases _regs with ⟨rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rv rroom
  let path : List (Fin 314) := [161, 162]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+644,[]), (c.base+648,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rv,rroom]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g120)) u := by
    change Segment c.base t [(c.base+644,[]), (c.base+648,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64) < c.a.q.event 64 then .bad else .g121)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock121 (_e : Boundary c s) : Advances c s (.g121) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+652 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [163]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+652,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g121)) u := by
    change Segment c.base t [(c.base+652,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock123 (_e : Boundary c s) : Advances c s (.g123) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+656 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rstate rsz rkind
  let path : List (Fin 314) := [164, 165]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+656,[]), (c.base+660,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rstate,rsz,rkind]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g123)) u := by
    change Segment c.base t [(c.base+656,[]), (c.base+660,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 16#64 then .g130 else .g124)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock124 (_e : Boundary c s) : Advances c s (.g124) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+664 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev rsz
  let path : List (Fin 314) := [166, 167]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+664,[]), (c.base+668,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,rsz]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g124)) u := by
    change Segment c.base t [(c.base+664,[]), (c.base+668,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 64#64 then .bad else .g125)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock125 (_e : Boundary c s) : Advances c s (.g125) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+672 := h.pc
  have _regs : t.readReg64 .x0 = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem125 := h.fixed.inputs.owns125_125  _seen _safe
  have can125 := h.fixed.reads (c.a.input + word 24) (.inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩)))
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rev mem125 can125
  let path : List (Fin 314) := [168, 169, 170]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+672,[.read (c.a.input + word 24) 8]), (c.base+676,[]), (c.base+680,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rev,mem125,can125]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g125)) u := by
    change Segment c.base t [(c.base+672,[.read (c.a.input + word 24) 8]), (c.base+676,[]), (c.base+680,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 < 1#64 then .bad else .g127)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,mem125,can125,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock127 (_e : Boundary c s) : Advances c s (.g127) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+684 := h.pc
  have _regs : t.readReg64 .x5 = c.a.q.event 24 := h.values
  have rv := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rv
  let path : List (Fin 314) := [171, 172]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+684,[]), (c.base+688,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rv]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g127)) u := by
    change Segment c.base t [(c.base+684,[]), (c.base+688,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 ≥ 33#64 then .bad else .g128)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,hb,nh]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock128 (_e : Boundary c s) : Advances c s (.g128) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+692 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img
  let path : List (Fin 314) := [173]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+692,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g128)) u := by
    change Segment c.base t [(c.base+692,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])


end Libp2p.CheckEvent.ARM64
