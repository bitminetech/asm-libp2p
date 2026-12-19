import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock130 (_e : Boundary r c s) : Advances c r s (.g130) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+791 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 836 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [180, 181]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+791,4,none,none⟩, ⟨c.base+795,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g130)) u := by
    change Segment r c.base t [⟨c.base+791,4,none,none⟩, ⟨c.base+795,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 17#64 then .g137 else .g131)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock131 (_e : Boundary r c s) : Advances c r s (.g131) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+797 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [182, 183]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+797,4,none,none⟩, ⟨c.base+801,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g131)) u := by
    change Segment r c.base t [⟨c.base+797,4,none,none⟩, ⟨c.base+801,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 32#64 then .bad else .g132)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock132 (_e : Boundary r c s) : Advances c r s (.g132) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+807 := h.pc
  have _regs : t.regs.rdi = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem132 := h.fixed.inputs.owns132_132  _seen _safe
  have can132 := _e.reads (c.a.input + word 24) (.inr (.inl (.inr (.inl ⟨24, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev mem132 can132 jump
  let path : List (Fin 323) := [184, 185, 186]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+807,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+811,4,none,none⟩, ⟨c.base+815,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,mem132,can132,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g132)) u := by
    change Segment r c.base t [⟨c.base+807,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+811,4,none,none⟩, ⟨c.base+815,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 < 1#64 then .bad else .g134)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,mem132,can132,jump,hb,nh]

theorem advanceBlock134 (_e : Boundary r c s) : Advances c r s (.g134) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+821 := h.pc
  have _regs : t.regs.rax = c.a.q.event 24 := h.values
  have rv := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv jump
  let path : List (Fin 323) := [187, 188]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+821,4,none,none⟩, ⟨c.base+825,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g134)) u := by
    change Segment r c.base t [⟨c.base+821,4,none,none⟩, ⟨c.base+825,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 ≥ 4#64 then .bad else .g135)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,jump,hb,nh]

theorem advanceBlock135 (_e : Boundary r c s) : Advances c r s (.g135) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+831 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [189]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+831,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g135)) u := by
    change Segment r c.base t [⟨c.base+831,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock137 (_e : Boundary r c s) : Advances c r s (.g137) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+836 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 857 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [190, 191]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+836,4,none,none⟩, ⟨c.base+840,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g137)) u := by
    change Segment r c.base t [⟨c.base+836,4,none,none⟩, ⟨c.base+840,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 18#64 then .g141 else .g138)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock138 (_e : Boundary r c s) : Advances c r s (.g138) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+842 := h.pc
  have _regs : t.regs.rcx = c.a.q.event 0 := h.values
  have rsz := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rsz jump
  let path : List (Fin 323) := [192, 193]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+842,4,none,none⟩, ⟨c.base+846,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g138)) u := by
    change Segment r c.base t [⟨c.base+842,4,none,none⟩, ⟨c.base+846,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 32#64 then .bad else .g139)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,jump,hb,nh]

theorem advanceBlock139 (_e : Boundary r c s) : Advances c r s (.g139) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+852 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [194]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+852,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g139)) u := by
    change Segment r c.base t [⟨c.base+852,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock141 (_e : Boundary r c s) : Advances c r s (.g141) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+857 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 926 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [195, 196]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+857,4,none,none⟩, ⟨c.base+861,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g141)) u := by
    change Segment r c.base t [⟨c.base+857,4,none,none⟩, ⟨c.base+861,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 19#64 then .g150 else .g142)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock142 (_e : Boundary r c s) : Advances c r s (.g142) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+863 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [197, 198]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+863,7,none,none⟩, ⟨c.base+870,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g142)) u := by
    change Segment r c.base t [⟨c.base+863,7,none,none⟩, ⟨c.base+870,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 160#64 then .bad else .g143)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock143 (_e : Boundary r c s) : Advances c r s (.g143) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+876 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem143 := h.fixed.inputs.owns143_143  _seen _safe
  have can143 := _e.reads (c.a.input + word 16) (.inr (.inl (.inr (.inl ⟨16, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz mem143 can143 jump
  let path : List (Fin 323) := [199, 200, 201]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+876,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+880,4,none,none⟩, ⟨c.base+884,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,mem143,can143,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g143)) u := by
    change Segment r c.base t [⟨c.base+876,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+880,4,none,none⟩, ⟨c.base+884,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 16 < 1#64 then .bad else .g145)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem143,can143,jump,hb,nh]


end Libp2p.CheckEvent.X86_64
