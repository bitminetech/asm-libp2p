import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock33 (_e : Boundary r c s) : Advances c r s (.g33) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+193 := h.pc
  have _regs : t.regs.rcx = c.a.q.event 0 := h.values
  have rsz := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rsz jump
  let path : List (Fin 323) := [46, 47]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+193,4,none,none⟩, ⟨c.base+197,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g33)) u := by
    change Segment r c.base t [⟨c.base+193,4,none,none⟩, ⟨c.base+197,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 32#64 then .bad else .g34)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,jump,hb,nh]

theorem advanceBlock34 (_e : Boundary r c s) : Advances c r s (.g34) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+203 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [48]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+203,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g34)) u := by
    change Segment r c.base t [⟨c.base+203,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock36 (_e : Boundary r c s) : Advances c r s (.g36) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+208 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 283 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [49, 50]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+208,4,none,none⟩, ⟨c.base+212,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g36)) u := by
    change Segment r c.base t [⟨c.base+208,4,none,none⟩, ⟨c.base+212,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 7#64 then .g48 else .g37)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock37 (_e : Boundary r c s) : Advances c r s (.g37) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+214 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz jump
  let path : List (Fin 323) := [51, 52]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+214,7,none,none⟩, ⟨c.base+221,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g37)) u := by
    change Segment r c.base t [⟨c.base+214,7,none,none⟩, ⟨c.base+221,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 128#64 then .bad else .g38)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,jump,hb,nh]

theorem advanceBlock38 (_e : Boundary r c s) : Advances c r s (.g38) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+227 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state := h.values
  rcases _regs with ⟨rev,rstate⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem38 := h.fixed.inputs.owns38_38  _seen _safe
  have can38 := _e.reads (c.a.input + word 56) (.inr (.inl (.inr (.inl ⟨56, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate mem38 can38 jump
  let path : List (Fin 323) := [53, 54, 55]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+227,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+231,4,none,none⟩, ⟨c.base+235,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,mem38,can38,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g38)) u := by
    change Segment r c.base t [⟨c.base+227,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+231,4,none,none⟩, ⟨c.base+235,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 ≥ 49#64 then .bad else .g40)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,mem38,can38,jump,hb,nh]

theorem advanceBlock40 (_e : Boundary r c s) : Advances c r s (.g40) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+241 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state := h.values
  rcases _regs with ⟨rev,rstate⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem40 := h.fixed.inputs.owns40_40  _seen _safe
  have can40 := _e.reads (c.a.input + word 112) (.inr (.inl (.inr (.inl ⟨112, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate mem40 can40 jump
  let path : List (Fin 323) := [56, 57, 58]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+241,4,(some (c.a.input + word 112,8)),none⟩, ⟨c.base+245,4,none,none⟩, ⟨c.base+249,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,mem40,can40,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g40)) u := by
    change Segment r c.base t [⟨c.base+241,4,(some (c.a.input + word 112,8)),none⟩, ⟨c.base+245,4,none,none⟩, ⟨c.base+249,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 112 ≥ 2#64 then .bad else .g42)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,mem40,can40,jump,hb,nh]

theorem advanceBlock42 (_e : Boundary r c s) : Advances c r s (.g42) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+255 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 112 := h.values
  rcases _regs with ⟨rev,rstate,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 278 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rv jump
  let path : List (Fin 323) := [59, 60]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+255,4,none,none⟩, ⟨c.base+259,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g42)) u := by
    change Segment r c.base t [⟨c.base+255,4,none,none⟩, ⟨c.base+259,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 112 = 0#64 then .g46 else .g43)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rv,jump,hb]

theorem advanceBlock43 (_e : Boundary r c s) : Advances c r s (.g43) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+261 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state := h.values
  rcases _regs with ⟨rev,rstate⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem43 := h.fixed.inputs.owns43_43  _seen _safe
  have can43 := _e.reads (c.a.state + word 1520) (.inr (.inl (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate mem43 can43 jump
  let path : List (Fin 323) := [61, 62, 63]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+261,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+268,4,none,none⟩, ⟨c.base+272,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,mem43,can43,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g43)) u := by
    change Segment r c.base t [⟨c.base+261,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+268,4,none,none⟩, ⟨c.base+272,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 1520 = 0#64 then .bad else .g46)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,mem43,can43,jump,hb]

theorem advanceBlock46 (_e : Boundary r c s) : Advances c r s (.g46) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+278 := h.pc
  have _regs : t.regs.rdi = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1363 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev jump
  let path : List (Fin 323) := [64]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+278,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g46)) u := by
    change Segment r c.base t [⟨c.base+278,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.address)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,jump]

theorem advanceBlock48 (_e : Boundary r c s) : Advances c r s (.g48) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+283 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 294 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [65, 66]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+283,4,none,none⟩, ⟨c.base+287,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g48)) u := by
    change Segment r c.base t [⟨c.base+283,4,none,none⟩, ⟨c.base+287,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 8#64 then .g51 else .g49)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock49 (_e : Boundary r c s) : Advances c r s (.g49) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+289 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [67]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+289,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g49)) u := by
    change Segment r c.base t [⟨c.base+289,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]


end Libp2p.CheckEvent.X86_64
