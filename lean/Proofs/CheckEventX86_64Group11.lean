import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock203 (_e : Boundary r c s) : Advances c r s (.g203) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1257 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem203 := h.fixed.inputs.owns203_203  _seen _safe
  have can203 := _e.reads (c.a.input + word 32) (.inr (.inl (.inr (.inl ⟨32, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz mem203 can203 jump
  let path : List (Fin 323) := [288, 289, 290]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1257,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1261,4,none,none⟩, ⟨c.base+1265,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,mem203,can203,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g203)) u := by
    change Segment r c.base t [⟨c.base+1257,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1261,4,none,none⟩, ⟨c.base+1265,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 < 1#64 then .bad else .g205)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem203,can203,jump,hb,nh]

theorem advanceBlock205 (_e : Boundary r c s) : Advances c r s (.g205) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1267 := h.pc
  have _regs : t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32 := h.values
  rcases _regs with ⟨rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rsz rv jump
  let path : List (Fin 323) := [291, 292]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1267,6,none,none⟩, ⟨c.base+1273,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g205)) u := by
    change Segment r c.base t [⟨c.base+1267,6,none,none⟩, ⟨c.base+1273,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 32 ≥ 257#64 then .bad else .g206)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,rv,jump,hb,nh]

theorem advanceBlock206 (_e : Boundary r c s) : Advances c r s (.g206) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1275 := h.pc
  have _regs : t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32 := h.values
  rcases _regs with ⟨rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rsz rv jump
  let path : List (Fin 323) := [293, 294, 295, 296]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1275,3,none,none⟩, ⟨c.base+1278,4,none,none⟩, ⟨c.base+1282,3,none,none⟩, ⟨c.base+1285,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g206)) u := by
    change Segment r c.base t [⟨c.base+1275,3,none,none⟩, ⟨c.base+1278,4,none,none⟩, ⟨c.base+1282,3,none,none⟩, ⟨c.base+1285,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 40#64) < c.a.q.event 32 then .bad else .g208)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rsz,rv,jump,hb,nh]

theorem advanceBlock208 (_e : Boundary r c s) : Advances c r s (.g208) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1287 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [297]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1287,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g208)) u := by
    change Segment r c.base t [⟨c.base+1287,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock210 (_e : Boundary r c s) : Advances c r s (.g210) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1289 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [298, 299]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1289,4,none,none⟩, ⟨c.base+1293,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g210)) u := by
    change Segment r c.base t [⟨c.base+1289,4,none,none⟩, ⟨c.base+1293,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 24#64 then .bad else .g211)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock211 (_e : Boundary r c s) : Advances c r s (.g211) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1295 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz jump
  let path : List (Fin 323) := [300, 301]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1295,4,none,none⟩, ⟨c.base+1299,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g211)) u := by
    change Segment r c.base t [⟨c.base+1295,4,none,none⟩, ⟨c.base+1299,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 64#64 then .bad else .g212)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,jump,hb,nh]

theorem advanceBlock212 (_e : Boundary r c s) : Advances c r s (.g212) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1301 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem212 := h.fixed.inputs.owns212_212  _seen _safe
  have can212 := _e.reads (c.a.state + word 1520) (.inr (.inl (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz mem212 can212 jump
  let path : List (Fin 323) := [302, 303, 304]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1301,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+1308,4,none,none⟩, ⟨c.base+1312,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,mem212,can212,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g212)) u := by
    change Segment r c.base t [⟨c.base+1301,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+1308,4,none,none⟩, ⟨c.base+1312,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 1520 = 0#64 then .bad else .g214)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,mem212,can212,jump,hb]

theorem advanceBlock214 (_e : Boundary r c s) : Advances c r s (.g214) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1314 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [305, 306]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1314,7,none,none⟩, ⟨c.base+1321,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g214)) u := by
    change Segment r c.base t [⟨c.base+1314,7,none,none⟩, ⟨c.base+1321,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 ≥ 65601#64 then .bad else .g215)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock215 (_e : Boundary r c s) : Advances c r s (.g215) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1323 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem215 := h.fixed.inputs.owns215_215  _seen _safe
  have can215 := _e.reads (c.a.input + word 56) (.inr (.inl (.inr (.inl ⟨56, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz mem215 can215 jump
  let path : List (Fin 323) := [307, 308, 309]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1323,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+1327,6,none,none⟩, ⟨c.base+1333,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,mem215,can215,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g215)) u := by
    change Segment r c.base t [⟨c.base+1323,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+1327,6,none,none⟩, ⟨c.base+1333,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 56 ≥ 65536#64 then .bad else .g217)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem215,can215,jump,hb,nh]

theorem advanceBlock217 (_e : Boundary r c s) : Advances c r s (.g217) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1335 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56 := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz rv jump
  let path : List (Fin 323) := [310, 311, 312, 313]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1335,3,none,none⟩, ⟨c.base+1338,4,none,none⟩, ⟨c.base+1342,3,none,none⟩, ⟨c.base+1345,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g217)) u := by
    change Segment r c.base t [⟨c.base+1335,3,none,none⟩, ⟨c.base+1338,4,none,none⟩, ⟨c.base+1342,3,none,none⟩, ⟨c.base+1345,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (c.a.q.event 0 - 64#64) < c.a.q.event 56 then .bad else .g219)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,rv,jump,hb,nh]

theorem advanceBlock219 (_e : Boundary r c s) : Advances c r s (.g219) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1347 := h.pc
  have _regs : t.regs.rdi = c.a.input := h.values
  have rev := _regs
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1363 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev jump
  let path : List (Fin 323) := [314]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1347,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g219)) u := by
    change Segment r c.base t [⟨c.base+1347,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.address)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,jump]


end Libp2p.CheckEvent.X86_64
