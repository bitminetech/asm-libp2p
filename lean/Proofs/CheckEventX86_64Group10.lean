import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock180 (_e : Boundary r c s) : Advances c r s (.g180) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1141 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 24 ∧ t.regs.r9 = (c.a.q.event 0 - 56#64) := h.values
  rcases _regs with ⟨rev,rstate,rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem180 := h.fixed.inputs.owns180_180  _seen _safe
  have can180 := _e.reads (c.a.state + word 688) (.inr (.inl (.inr (.inr ⟨688, by decide, by decide, rfl⟩))))
  have mem183 := h.fixed.inputs.owns180_183  _seen _safe
  have can183 := _e.reads (c.a.input + word 32) (.inr (.inl (.inr (.inl ⟨32, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rv rroom mem180 can180 mem183 can183 jump
  let path : List (Fin 323) := [256, 257, 258, 259, 260, 261]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1141,7,(some (c.a.state + word 688,8)),none⟩, ⟨c.base+1148,3,none,none⟩, ⟨c.base+1151,4,none,none⟩, ⟨c.base+1155,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1159,3,none,none⟩, ⟨c.base+1162,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rv,rroom,mem180,can180,mem183,can183,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g180)) u := by
    change Segment r c.base t [⟨c.base+1141,7,(some (c.a.state + word 688,8)),none⟩, ⟨c.base+1148,3,none,none⟩, ⟨c.base+1151,4,none,none⟩, ⟨c.base+1155,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1159,3,none,none⟩, ⟨c.base+1162,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 688 < c.a.q.event 32 then .bad else .g185)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rv,rroom,mem180,can180,mem183,can183,jump,hb,nh]

theorem advanceBlock185 (_e : Boundary r c s) : Advances c r s (.g185) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1168 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 32 ∧ t.regs.r9 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688 := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rv rroom rlimit jump
  let path : List (Fin 323) := [262, 263]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1168,3,none,none⟩, ⟨c.base+1171,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rv,rroom,rlimit,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g185)) u := by
    change Segment r c.base t [⟨c.base+1168,3,none,none⟩, ⟨c.base+1171,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) < c.a.q.event 32 then .bad else .g186)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rv,rroom,rlimit,jump,hb,nh]

theorem advanceBlock186 (_e : Boundary r c s) : Advances c r s (.g186) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1177 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 32 ∧ t.regs.r9 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688 := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem188 := h.fixed.inputs.owns186_188  _seen _safe
  have can188 := _e.reads (c.a.input + word 40) (.inr (.inl (.inr (.inl ⟨40, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rv rroom rlimit mem188 can188 jump
  let path : List (Fin 323) := [264, 265, 266, 267, 268]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1177,3,none,none⟩, ⟨c.base+1180,4,none,none⟩, ⟨c.base+1184,4,(some (c.a.input + word 40,8)),none⟩, ⟨c.base+1188,3,none,none⟩, ⟨c.base+1191,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rv,rroom,rlimit,mem188,can188,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g186)) u := by
    change Segment r c.base t [⟨c.base+1177,3,none,none⟩, ⟨c.base+1180,4,none,none⟩, ⟨c.base+1184,4,(some (c.a.input + word 40,8)),none⟩, ⟨c.base+1188,3,none,none⟩, ⟨c.base+1191,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 688 < c.a.q.event 40 then .bad else .g190)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rv,rroom,rlimit,mem188,can188,jump,hb,nh]

theorem advanceBlock190 (_e : Boundary r c s) : Advances c r s (.g190) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1197 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 40 ∧ t.regs.r9 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688 := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rv rroom rlimit jump
  let path : List (Fin 323) := [269, 270]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1197,3,none,none⟩, ⟨c.base+1200,6,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rv,rroom,rlimit,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g190)) u := by
    change Segment r c.base t [⟨c.base+1197,3,none,none⟩, ⟨c.base+1200,6,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) < c.a.q.event 40 then .bad else .g191)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rv,rroom,rlimit,jump,hb,nh]

theorem advanceBlock191 (_e : Boundary r c s) : Advances c r s (.g191) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1206 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 40 ∧ t.regs.r9 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688 := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem193 := h.fixed.inputs.owns191_193  _seen _safe
  have can193 := _e.reads (c.a.input + word 48) (.inr (.inl (.inr (.inl ⟨48, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rv rroom rlimit mem193 can193 jump
  let path : List (Fin 323) := [271, 272, 273, 274, 275]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1206,3,none,none⟩, ⟨c.base+1209,4,none,none⟩, ⟨c.base+1213,4,(some (c.a.input + word 48,8)),none⟩, ⟨c.base+1217,3,none,none⟩, ⟨c.base+1220,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rv,rroom,rlimit,mem193,can193,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g191)) u := by
    change Segment r c.base t [⟨c.base+1206,3,none,none⟩, ⟨c.base+1209,4,none,none⟩, ⟨c.base+1213,4,(some (c.a.input + word 48,8)),none⟩, ⟨c.base+1217,3,none,none⟩, ⟨c.base+1220,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.state 688 < c.a.q.event 48 then .bad else .g195)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rv,rroom,rlimit,mem193,can193,jump,hb,nh]

theorem advanceBlock195 (_e : Boundary r c s) : Advances c r s (.g195) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1222 := h.pc
  have _regs : t.regs.rax = c.a.q.event 48 ∧ t.regs.r9 = (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64) := h.values
  rcases _regs with ⟨rv,rroom⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv rroom jump
  let path : List (Fin 323) := [276, 277]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1222,3,none,none⟩, ⟨c.base+1225,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,rroom,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g195)) u := by
    change Segment r c.base t [⟨c.base+1222,3,none,none⟩, ⟨c.base+1225,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64) < c.a.q.event 48 then .bad else .g196)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,jump,hb,nh]

theorem advanceBlock196 (_e : Boundary r c s) : Advances c r s (.g196) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1227 := h.pc
  have _regs : True := h.values
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1356 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img jump
  let path : List (Fin 323) := [278]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1227,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g196)) u := by
    change Segment r c.base t [⟨c.base+1227,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (.ok)
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,jump]

theorem advanceBlock198 (_e : Boundary r c s) : Advances c r s (.g198) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1229 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8 := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1289 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rstate rsz rkind jump
  let path : List (Fin 323) := [279, 280]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1229,4,none,none⟩, ⟨c.base+1233,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g198)) u := by
    change Segment r c.base t [⟨c.base+1229,4,none,none⟩, ⟨c.base+1233,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 8 ≠ 23#64 then .g210 else .g199)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rstate,rsz,rkind,jump,hb]

theorem advanceBlock199 (_e : Boundary r c s) : Advances c r s (.g199) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1235 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz jump
  let path : List (Fin 323) := [281, 282]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1235,4,none,none⟩, ⟨c.base+1239,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g199)) u := by
    change Segment r c.base t [⟨c.base+1235,4,none,none⟩, ⟨c.base+1239,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 0 < 40#64 then .bad else .g200)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,jump,hb,nh]

theorem advanceBlock200 (_e : Boundary r c s) : Advances c r s (.g200) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1241 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 := h.values
  rcases _regs with ⟨rev,rsz⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have mem200 := h.fixed.inputs.owns200_200  _seen _safe
  have can200 := _e.reads (c.a.input + word 24) (.inr (.inl (.inr (.inl ⟨24, _safe, by decide, rfl⟩))))
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz mem200 can200 jump
  let path : List (Fin 323) := [283, 284, 285]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1241,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+1245,4,none,none⟩, ⟨c.base+1249,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,mem200,can200,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g200)) u := by
    change Segment r c.base t [⟨c.base+1241,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+1245,4,none,none⟩, ⟨c.base+1249,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 < 1#64 then .bad else .g202)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_lt.mpr hb | have nh := Nat.not_le.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,mem200,can200,jump,hb,nh]

theorem advanceBlock202 (_e : Boundary r c s) : Advances c r s (.g202) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+1251 := h.pc
  have _regs : t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24 := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 1349 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rev rsz rv jump
  let path : List (Fin 323) := [286, 287]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+1251,4,none,none⟩, ⟨c.base+1255,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rev,rsz,rv,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g202)) u := by
    change Segment r c.base t [⟨c.base+1251,4,none,none⟩, ⟨c.base+1255,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if c.a.q.event 24 ≥ 3#64 then .bad else .g203)
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals first | have nh := Nat.not_le.mpr hb | have nh := Nat.not_lt.mpr hb | have nh := hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [u, path, roll, BitVec.ofNat_add, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rev,rsz,rv,jump,hb,nh]


end Libp2p.CheckEvent.X86_64
