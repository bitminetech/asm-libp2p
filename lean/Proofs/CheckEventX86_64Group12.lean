import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

theorem advanceBlock67 (_e : Boundary r c s) (off n pos len : Nat) : Advances c r s (.g67 off n pos len) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+411 := h.pc
  have _regs : t.regs.rsi = (c.a.input + word pos) ∧ t.regs.r8 = word len ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rchar,rlen,rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 398 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rchar rlen rv rroom rcursor jump
  let path : List (Fin 323) := [93, 94, 95, 96]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+411,4,none,none⟩, ⟨c.base+415,4,none,none⟩, ⟨c.base+419,4,none,none⟩, ⟨c.base+423,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g67 off n pos len)) u := by
    change Segment r c.base t [⟨c.base+411,4,none,none⟩, ⟨c.base+415,4,none,none⟩, ⟨c.base+419,4,none,none⟩, ⟨c.base+423,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n)
  have dec := word_pred len _safe
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals try simp only [regs65,regs59,dec]
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rchar,rlen,rv,rroom,rcursor,jump,hb]

theorem advanceBlock70 (_e : Boundary r c s) (off n : Nat) : Advances c r s (.g70 off n) := by
  intro x t _seen _safe h
  have pc : t.rip = c.base+425 := h.pc
  have _regs : t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  have jump := _e.target 352 (by decide)
  simp [word, BitVec.add_assoc, Input.field,read] at pc live sp img rv rroom rcursor jump
  let path : List (Fin 323) := [97, 98, 99, 100, 101]
  have run : Located c.base t path ∧ trace t path = [⟨c.base+425,7,none,none⟩, ⟨c.base+432,7,none,none⟩, ⟨c.base+439,4,none,none⟩, ⟨c.base+443,4,none,none⟩, ⟨c.base+447,2,none,none⟩] ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path, trace, Located, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read,
      pc,live,sp,img,rv,rroom,rcursor,jump]
  let u := roll t path
  have segment : Segment r c.base t (events c (.g70 off n)) u := by
    change Segment r c.base t [⟨c.base+425,7,none,none⟩, ⟨c.base+432,7,none,none⟩, ⟨c.base+439,4,none,none⟩, ⟨c.base+443,4,none,none⟩, ⟨c.base+447,2,none,none⟩] u
    rw [← run.2.1]; exact run.1.run _e.rightsCode run.2.2
  refine ⟨u,segment,?_⟩
  change AtGate c s x u (if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74)
  have dec := word_pred n _safe
  split
  all_goals rename_i hb
  all_goals try simp [word, BitVec.add_assoc, Input.field,read, ge_iff_le, BitVec.lt_def, BitVec.le_def, ne_eq] at hb
  all_goals refine ⟨h.fixed.update ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals try simp only [regs65,regs59,dec]
  all_goals simp [u, path, roll, BitVec.ofNat_add, BitVec.sub_sub, plus, load, store, callEffect, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      PbNext.X86_64.unequal, PbNext.X86_64.below, PbNext.X86_64.aboveEq, OnStreamClose.X86_64.eqFlag,
      Value.uval, ShellSize.X86_64.trunc_quad, PbNext.X86_64.byteLoad, Value.writeView, saved, VarintLength.X86_64.ambient, permits, word, BitVec.add_assoc, Input.field,read, BitVec.lt_def, BitVec.le_def, Input.field,
      pc,live,sp,img,rv,rroom,rcursor,jump,hb]


end Libp2p.CheckEvent.X86_64
