import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock51 (_e : Boundary r c s) : Advances c r s (.g51) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+294 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 454 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [68, 69]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+294,4,none,none⟩, ⟨c.base+298,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g51)) u := by
    change Segment r c.base t [⟨c.base+294,4,none,none⟩, ⟨c.base+298,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 9#64 then .g76 else .g52)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock52 (_e : Boundary r c s) : Advances c r s (.g52) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+304 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [70, 71]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+304,4,none,none⟩, ⟨c.base+308,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g52)) u := by
    change Segment r c.base t [⟨c.base+304,4,none,none⟩, ⟨c.base+308,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 40#64 then .bad else .g53)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock53 (_e : Boundary r c s) : Advances c r s (.g53) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+314 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem53 := h.fixed.inputs.owns53_53  _seen _safe
  have can53 := _e.reads (c.a.input + word 32) (.inr (.inl (.inr (.inl ⟨32, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz mem53 can53 jump
  let path : List (Fin 323) := [72, 73, 74]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+314,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+318,4,none,none⟩, ⟨c.base+322,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,mem53,can53,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g53)) u := by
    change Segment r c.base t [⟨c.base+314,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+318,4,none,none⟩, ⟨c.base+322,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 < 1#64 then .bad else .g55)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem53,can53,jump,hb,nh]

theorem advanceBlock55 (_e : Boundary r c s) : Advances c r s (.g55) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+328 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32 := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz rv jump
  let path : List (Fin 323) := [75, 76]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+328,4,none,none⟩, ⟨c.base+332,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g55)) u := by
    change Segment r c.base t [⟨c.base+328,4,none,none⟩, ⟨c.base+332,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 ≥ 5#64 then .bad else .g56)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,rv,jump,hb,nh]

theorem advanceBlock56 (_e : Boundary r c s) : Advances c r s (.g56) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+338 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32 := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz rv
  let path : List (Fin 323) := [77, 78, 79, 80]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+338,3,none,none⟩, ⟨c.base+341,4,none,none⟩, ⟨c.base+345,3,none,none⟩, ⟨c.base+348,4,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,rv]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g56)) u := by
    change Segment r c.base t [⟨c.base+338,3,none,none⟩, ⟨c.base+341,4,none,none⟩, ⟨c.base+345,3,none,none⟩, ⟨c.base+348,4,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.g59 40 (c.a.q.field 32))
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,rv]

theorem advanceBlock59 (_e : Boundary r c s) (off n : Nat) : Advances c r s (.g59 off n) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+352 := h.pc
  have _regs : t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv rroom rcursor jump
  let path : List (Fin 323) := [81, 82]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+352,7,none,none⟩, ⟨c.base+359,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,rroom,rcursor,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g59 off n)) u := by
    change Segment r c.base t [⟨c.base+352,7,none,none⟩, ⟨c.base+359,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - word off) < 136#64 then .bad else .g60 off n)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,rcursor,jump,hb,nh]

theorem advanceBlock60 (_e : Boundary r c s) (off n : Nat) : Advances c r s (.g60 off n) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+365 := h.pc
  have _regs : t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem60 := h.fixed.inputs.owns60_60 off n _seen _safe
  have can60 := _e.reads (c.a.input + word off) (.inr (.inl (.inr (.inl ⟨off, _safe.1, _safe.2, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv rroom rcursor mem60 can60 jump
  let path : List (Fin 323) := [83, 84, 85]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+365,3,(some (c.a.input + word off,8)),none⟩, ⟨c.base+368,4,none,none⟩, ⟨c.base+372,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,rroom,rcursor,mem60,can60,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g60 off n)) u := by
    change Segment r c.base t [⟨c.base+365,3,(some (c.a.input + word off,8)),none⟩, ⟨c.base+368,4,none,none⟩, ⟨c.base+372,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event off < 1#64 then .bad else .g62 off n)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,rcursor,mem60,can60,jump,hb,nh]

theorem advanceBlock62 (_e : Boundary r c s) (off n : Nat) : Advances c r s (.g62 off n) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+378 := h.pc
  have _regs : t.regs.r8 = c.a.q.event off ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rlen,rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rlen rv rroom rcursor jump
  let path : List (Fin 323) := [86, 87]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+378,7,none,none⟩, ⟨c.base+385,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rlen,rv,rroom,rcursor,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g62 off n)) u := by
    change Segment r c.base t [⟨c.base+378,7,none,none⟩, ⟨c.base+385,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event off ≥ 129#64 then .bad else .g63 off n)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rlen,rv,rroom,rcursor,jump,hb,nh]

theorem advanceBlock63 (_e : Boundary r c s) (off n : Nat) : Advances c r s (.g63 off n) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+391 := h.pc
  have _regs : t.regs.r8 = c.a.q.event off ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rlen,rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rlen rv rroom rcursor
  let path : List (Fin 323) := [88, 89]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+391,3,none,none⟩, ⟨c.base+394,4,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rlen,rv,rroom,rcursor]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g63 off n)) u := by
    change Segment r c.base t [⟨c.base+391,3,none,none⟩, ⟨c.base+394,4,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.g65 off n (off+8) (c.a.q.field off))
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rlen,rv,rroom,rcursor]

theorem advanceBlock65 (_e : Boundary r c s) (off n pos len : Nat) : Advances c r s (.g65 off n pos len) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+398 := h.pc
  have _regs : t.regs.rsi = (c.a.input + word pos) ∧ t.regs.r8 = word len ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rchar,rlen,rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem65 := h.fixed.inputs.owns65_65 off n pos len _seen _safe
  have can65 := _e.byteReads (c.a.input + word pos) (⟨pos, _safe, rfl⟩)
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rchar rlen rv rroom rcursor mem65 can65 jump
  let path : List (Fin 323) := [90, 91, 92]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+398,3,(some (c.a.input + word pos,1)),none⟩, ⟨c.base+401,4,none,none⟩, ⟨c.base+405,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor,mem65,can65,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g65 off n pos len)) u := by
    change Segment r c.base t [⟨c.base+398,3,(some (c.a.input + word pos,1)),none⟩, ⟨c.base+401,4,none,none⟩, ⟨c.base+405,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.octet pos).setWidth 64 = 10#64 then .bad else .g67 off n pos len)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor,mem65,can65,jump,hb]

theorem advanceBlock74 (_e : Boundary r c s) : Advances c r s (.g74) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+449 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [102]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+449,5,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g74)) u := by
    change Segment r c.base t [⟨c.base+449,5,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]


end Libp2p.CheckEvent.X86_64
