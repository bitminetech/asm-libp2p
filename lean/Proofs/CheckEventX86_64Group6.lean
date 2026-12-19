import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock110 (_e : Boundary r c s) : Advances c r s (.g110) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+663 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem110 := h.fixed.inputs.owns110_110  _seen _safe
  have can110 := _e.reads (c.a.input + word 56) (.inr (.inl (.inr (.inl ⟨56, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz mem110 can110 jump
  let path : List (Fin 323) := [152, 153, 154]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+663,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+667,4,none,none⟩, ⟨c.base+671,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,mem110,can110,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g110)) u := by
    change Segment r c.base t [⟨c.base+663,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+667,4,none,none⟩, ⟨c.base+671,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 < 1#64 then .bad else .g112)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,mem110,can110,jump,hb,nh]

theorem advanceBlock112 (_e : Boundary r c s) : Advances c r s (.g112) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+677 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rv jump
  let path : List (Fin 323) := [155, 156]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+677,6,none,none⟩, ⟨c.base+683,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g112)) u := by
    change Segment r c.base t [⟨c.base+677,6,none,none⟩, ⟨c.base+683,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 ≥ 257#64 then .bad else .g113)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rv,jump,hb,nh]

theorem advanceBlock113 (_e : Boundary r c s) : Advances c r s (.g113) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+689 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rv jump
  let path : List (Fin 323) := [157, 158, 159, 160]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+689,3,none,none⟩, ⟨c.base+692,4,none,none⟩, ⟨c.base+696,3,none,none⟩, ⟨c.base+699,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g113)) u := by
    change Segment r c.base t [⟨c.base+689,3,none,none⟩, ⟨c.base+692,4,none,none⟩, ⟨c.base+696,3,none,none⟩, ⟨c.base+699,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 72#64) < c.a.q.event 56 then .bad else .g115)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rv,jump,hb,nh]

theorem advanceBlock115 (_e : Boundary r c s) : Advances c r s (.g115) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+705 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 56 ∧ t.regs.r9 = (c.a.q.event 0 - 72#64) := h.values
  rcases _regs with ⟨rev,rstate,rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem117 := h.fixed.inputs.owns115_117  _seen _safe
  have can117 := _e.reads (c.a.state + word 696) (.inr (.inl (.inr (.inr ⟨696, by decide, by decide, rfl⟩))))
  have mem118 := h.fixed.inputs.owns115_118  _seen _safe
  have can118 := _e.reads (c.a.input + word 64) (.inr (.inl (.inr (.inl ⟨64, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rv rroom mem117 can117 mem118 can118 jump
  let path : List (Fin 323) := [161, 162, 163, 164, 165, 166]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+705,3,none,none⟩, ⟨c.base+708,4,none,none⟩, ⟨c.base+712,7,(some (c.a.state + word 696,8)),none⟩, ⟨c.base+719,4,(some (c.a.input + word 64,8)),none⟩, ⟨c.base+723,3,none,none⟩, ⟨c.base+726,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rv,rroom,mem117,can117,mem118,can118,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g115)) u := by
    change Segment r c.base t [⟨c.base+705,3,none,none⟩, ⟨c.base+708,4,none,none⟩, ⟨c.base+712,7,(some (c.a.state + word 696,8)),none⟩, ⟨c.base+719,4,(some (c.a.input + word 64,8)),none⟩, ⟨c.base+723,3,none,none⟩, ⟨c.base+726,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 696 < c.a.q.event 64 then .bad else .g120)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rv,rroom,mem117,can117,mem118,can118,jump,hb,nh]

theorem advanceBlock120 (_e : Boundary r c s) : Advances c r s (.g120) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+732 := h.pc
  have _regs : t.regs.rax = c.a.q.event 64 ∧ t.regs.r9 = (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64) := h.values
  rcases _regs with ⟨rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv rroom jump
  let path : List (Fin 323) := [167, 168]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+732,3,none,none⟩, ⟨c.base+735,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,rroom,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g120)) u := by
    change Segment r c.base t [⟨c.base+732,3,none,none⟩, ⟨c.base+735,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64) < c.a.q.event 64 then .bad else .g121)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,jump,hb,nh]

theorem advanceBlock121 (_e : Boundary r c s) : Advances c r s (.g121) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+741 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [169]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+741,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g121)) u := by
    change Segment r c.base t [⟨c.base+741,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock123 (_e : Boundary r c s) : Advances c r s (.g123) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+746 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 791 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [170, 171]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+746,4,none,none⟩, ⟨c.base+750,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g123)) u := by
    change Segment r c.base t [⟨c.base+746,4,none,none⟩, ⟨c.base+750,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 16#64 then .g130 else .g124)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock124 (_e : Boundary r c s) : Advances c r s (.g124) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+752 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [172, 173]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+752,4,none,none⟩, ⟨c.base+756,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g124)) u := by
    change Segment r c.base t [⟨c.base+752,4,none,none⟩, ⟨c.base+756,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 64#64 then .bad else .g125)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock125 (_e : Boundary r c s) : Advances c r s (.g125) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+762 := h.pc
  have _regs : t.regs.rdi = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem125 := h.fixed.inputs.owns125_125  _seen _safe
  have can125 := _e.reads (c.a.input + word 24) (.inr (.inl (.inr (.inl ⟨24, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev mem125 can125 jump
  let path : List (Fin 323) := [174, 175, 176]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+762,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+766,4,none,none⟩, ⟨c.base+770,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,mem125,can125,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g125)) u := by
    change Segment r c.base t [⟨c.base+762,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+766,4,none,none⟩, ⟨c.base+770,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 < 1#64 then .bad else .g127)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,mem125,can125,jump,hb,nh]

theorem advanceBlock127 (_e : Boundary r c s) : Advances c r s (.g127) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+776 := h.pc
  have _regs : t.regs.rax = c.a.q.event 24 := h.values
  have rv := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv jump
  let path : List (Fin 323) := [177, 178]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+776,4,none,none⟩, ⟨c.base+780,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g127)) u := by
    change Segment r c.base t [⟨c.base+776,4,none,none⟩, ⟨c.base+780,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 ≥ 33#64 then .bad else .g128)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,jump,hb,nh]

theorem advanceBlock128 (_e : Boundary r c s) : Advances c r s (.g128) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+786 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [179]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+786,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g128)) u := by
    change Segment r c.base t [⟨c.base+786,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]


end Libp2p.CheckEvent.X86_64
