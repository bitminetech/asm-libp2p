import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

theorem advanceBlock67 (_e : Boundary c s) (off n pos len : Nat) : Advances c s (.g67 off n pos len) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+364 := h.pc
  have _regs : t.readReg64 .x1 = (c.a.input + word pos) ∧ t.readReg64 .x4 = word len ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rchar,rlen,rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rchar rlen rv rroom rcursor
  let path : List (Fin 314) := [91, 92, 93, 94]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+364,[]), (c.base+368,[]), (c.base+372,[]), (c.base+376,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g67 off n pos len)) u := by
    change Segment c.base t [(c.base+364,[]), (c.base+368,[]), (c.base+372,[]), (c.base+376,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n)
  have dec := word_pred len _safe
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals try simp only [regs65,regs59,dec]
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])

theorem advanceBlock70 (_e : Boundary c s) (off n : Nat) : Advances c s (.g70 off n) := by
  intro x t _seen _safe h
  have pc : t.pc = c.base+380 := h.pc
  have _regs : t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr] at pc live sp img rv rroom rcursor
  let path : List (Fin 314) := [95, 96, 97, 98, 99]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+380,[]), (c.base+384,[]), (c.base+388,[]), (c.base+392,[]), (c.base+396,[])] := by
    simp [path, trace, Located, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr,
      pc,live,sp,img,rv,rroom,rcursor]
  let u := roll c.base t path
  have segment : Segment c.base t (events c (.g70 off n)) u := by
    change Segment c.base t [(c.base+380,[]), (c.base+384,[]), (c.base+388,[]), (c.base+392,[]), (c.base+396,[])] u
    rw [← run.2]; exact run.1.run
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74)
  have dec := word_pred n _safe
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals try simp only [regs65,regs59,dec]
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, r64, address, State.setPC, State.writeReg64, State.setPState, RegFile.write,
      OnStreamClose.ARM64.compare_z, VarintLength.ARM64.compare_carry, kept, ambient, word, BitVec.add_assoc, Input.field,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x29,Reg.lr, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,rcursor,hb]
  all_goals try (intro j hj; simp [show j ≠ 0#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hj, show j ≠ 1#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hj, show j ≠ 2#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (2#5).toNat) hj, show j ≠ 3#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (3#5).toNat) hj, show j ≠ 4#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (4#5).toNat) hj, show j ≠ 5#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (5#5).toNat) hj, show j ≠ 6#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (6#5).toNat) hj, show j ≠ 7#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (7#5).toNat) hj, show j ≠ 8#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (8#5).toNat) hj, show j ≠ 9#5 by intro bad; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hj])


end Libp2p.CheckEvent.ARM64
