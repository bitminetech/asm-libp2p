import Proofs.PeerRISCV64Gate

noncomputable section
namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x2 read_x5 read_x10 write_x5)
open VarintGet.RISCV64 (write_x10)
open MplexHeader.RISCV64 (Outside)
open ShellSize.RISCV64 (execute_addi execute_add)

variable [placement : Placement]

theorem Active.cachedWord {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i) (slot : Slot)
    (dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (word : Address) (address : c.descriptor + imm.signExtend 64 = c.slot slot)
    (actual : mappedBytes (p.view t) (c.slot slot) 8 = word)
    (instr : (siteAt i).scalar = .LOAD (imm, r 2, dst, false, 8))
    (wr : ∀ m v, (wX_bits dst v).run m = .ok () (put m reg (castWord v)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    ClosedStep c p i t (advanceRegister c.base i t reg (castWord word)) ∧
      Active c p s (advanceRegister c.base i t reg (castWord word)) j :=
  a.load b (r 2) dst reg castWord imm c.descriptor (c.slot slot) word instr
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact a.stack))
    (.inr (.inr (.inr (.inl (c.slotWord slot))))) address (c.slotAligned b.stackAligned slot)
    actual ⟨c.frame, by simp [Call.loans], b.frameSpan (c.slotWord slot)⟩ wr
    notNext notSp volatileReg obs next

theorem Active.const {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i)
    (reg : Register) (value : RegisterType reg) (dst : regidx) (imm : BitVec 12)
    (instr : (siteAt i).scalar = .ITYPE (imm, r 0, dst, .ADDI))
    (wr : ∀ m, (wX_bits dst (0#64 + imm.signExtend 64)).run m = .ok () (put m reg value))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    ClosedStep c p i t (advanceRegister c.base i t reg value) ∧
      Active c p s (advanceRegister c.base i t reg value) j := by
  refine ⟨b.closeRegister a.stable a.loaded i a.pc reg value obs ?_,
    a.register reg value volatileReg notSp next⟩
  intro m _ _ ready
  apply ready.write_register reg value notNext
  rw [instr]
  exact execute_addi _ _ (r 0) dst imm 0 rfl (wr _)

theorem Active.addOffset {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 17)
    (node : t.regs.get? .x5 = some c.node) (raw : t.regs.get? .x10 = some c.raw) :
    let u := advanceRegister c.base 17 t .x5 (c.node + c.raw)
    ClosedStep c p 17 t u ∧ Active c p s u 18 := by
  refine ⟨b.closeRegister a.stable a.loaded 17 a.pc .x5 (c.node + c.raw) rfl ?_,
    a.register .x5 _ rfl (by decide) rfl⟩
  intro m regs _ ready
  apply ready.write_register .x5 _ (by decide)
  exact execute_add _ (r 5) (r 10) (r 5) c.node c.raw _
    (read_x5 _ _ (by rw [prepare_read (by decide), regs]; exact node))
    (read_x10 _ _ (by rw [prepare_read (by decide), regs]; exact raw)) (write_x5 _ _)

private theorem gate_join {c : Call} {p : Mapping} {s h : Machine}
    (b : Boundary c p s) (active : Active c p s h 20)
    (raw : h.regs.get? .x10 = some c.raw)
    (state : h.regs.get? .x5 = some (gateWord c p s))
    (one : h.regs.get? .x6 = some 1#64) :
    ∃ u, Prefix c p (20 :: if gateWord c p s = 1#64 then [] else [21]) h u ∧
      Active c p s u 22 ∧ u.mem = h.mem ∧
      u.regs.get? .x10 = some (if gateWord c p s = 1#64 then c.raw else 0) := by
  let word := gateWord c p s
  have target : sitePC c.base 20 + (6#13).signExtend 64 = sitePC c.base 22 := by
    change c.base + 50#64 + 6#64 = c.base + 56#64
    rw [BitVec.add_assoc]; rfl
  have left : ∀ m, m.regs = (prepare c.base 20 h).regs → (rX_bits (r 5)).run m = .ok word m :=
    fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact state)
  have right : ∀ m, m.regs = (prepare c.base 20 h).regs → (rX_bits (r 6)).run m = .ok 1#64 m := by
    intro m regs
    have got : m.regs.get? .x6 = some 1#64 := by
      rw [regs, prepare_read (by decide)]
      exact one
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 1#64 got]
  by_cases connected : gateWord c p s = 1#64
  · let z := branchState c.base 20 h true
    obtain ⟨gate, zActive⟩ := active.branch (j := 22) b (r 5) (r 6) 6 word 1 true
      (by simp [word, connected]) rfl left right target rfl rfl
    refine ⟨z, ?_, zActive, branch_mem _ 20 h true, ?_⟩
    · rw [if_pos connected]
      exact .cons gate (.nil _)
    · rw [if_pos connected, branch_other _ 20 h true .x10 (by decide) (by decide), raw]
  · let z := branchState c.base 20 h false
    obtain ⟨gate, zActive⟩ := active.branch (j := 21) b (r 5) (r 6) 6 word 1 false
      (by simp [word, connected]) rfl left right target (by exact pc_next _ 20 21 rfl) rfl
    let u := advanceRegister c.base 21 z .x10 0#64
    obtain ⟨clear, uActive⟩ := zActive.const b .x10 0#64 (r 10) 0 rfl
      (fun _ => rfl) (by decide) (by decide) rfl rfl (j := 22) rfl
    have uMem : u.mem = z.mem := rfl
    have zMem : z.mem = h.mem := branch_mem c.base 20 h false
    refine ⟨u, ?_, uActive, uMem.trans zMem, ?_⟩
    · rw [if_neg connected]
      exact .cons gate (.cons clear (.nil _))
    · rw [if_neg connected]
      exact advance_known c.base 21 z .x10 0#64 (by decide)

set_option maxHeartbeats 2000000 in
theorem gate_prefix {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 14)
    (temp : mappedBytes (p.view t) c.temporary 8 = c.raw)
    (node : mappedBytes (p.view t) (c.slot 3) 8 = c.node)
    (outside : Outside p s t [c.frame,c.out]) :
    ∃ u, Prefix c p (gateSites c p s) t u ∧ Active c p s u 22 ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some (if c.raw = 0 then 0 else if gateWord c p s = 1#64 then c.raw else 0) := by
  let a := advanceRegister c.base 14 t .x10 c.raw
  obtain ⟨read, aActive⟩ := active.cachedWord b 5 (r 10) .x10 id 40 c.raw rfl temp rfl
    write_x10 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, active.stack, Option.map_some]) (j := 15) rfl
  have aRaw : a.regs.get? .x10 = some c.raw := advance_known c.base 14 t .x10 c.raw (by decide)
  have branchTo : sitePC c.base 15 + (18#13).signExtend 64 = sitePC c.base 22 := by
    change c.base + 38#64 + 18#64 = c.base + 56#64
    rw [BitVec.add_assoc]; rfl
  by_cases absent : c.raw = 0
  · let d := branchState c.base 15 a true
    obtain ⟨branch, dActive⟩ := Active.branch (t := a) (j := 22) b aActive (r 10) (r 0)
      18 c.raw 0 true (by simp [absent]) rfl
      (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact aRaw))
      (fun _ _ => rfl) branchTo rfl rfl
    refine ⟨d, ?_, dActive, branch_mem _ 15 a true, ?_⟩
    · simp only [gateSites, absent, if_true, List.append_nil]
      exact .cons read (.cons branch (.nil _))
    · rw [branch_other _ 15 a true .x10 (by decide) (by decide), aRaw, absent]
      rfl
  · let d := branchState c.base 15 a false
    obtain ⟨branch, dActive⟩ := Active.branch (t := a) (j := 16) b aActive (r 10) (r 0)
      18 c.raw 0 false (by exact (decide_eq_false_iff_not.mpr absent).symm) rfl
      (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact aRaw))
      (fun _ _ => rfl) branchTo (by exact pc_next _ 15 16 rfl) rfl
    have dMem : d.mem = t.mem := branch_mem _ 15 a false
    have dRaw : d.regs.get? .x10 = some c.raw :=
      (branch_other _ 15 a false .x10 (by decide) (by decide)).trans aRaw
    let e := advanceRegister c.base 16 d .x5 c.node
    obtain ⟨readBase, eActive⟩ := dActive.cachedWord b 3 (r 5) .x5 id 24 c.node rfl
      (by simpa only [Placement.view, dMem] using node)
      rfl write_x5 (by decide) (by decide) rfl
      (by simp only [observed, wrapperEvent, dActive.stack, Option.map_some]) (j := 17) rfl
    have eRaw : e.regs.get? .x10 = some c.raw := (advance_other c.base 16 d .x5 .x10 c.node (by decide) (by decide) (by decide)).trans dRaw
    let f := advanceRegister c.base 17 e .x5 (c.node + c.raw)
    obtain ⟨add, fActive⟩ := eActive.addOffset b (advance_known c.base 16 d .x5 c.node (by decide)) eRaw
    have fMem : f.mem = t.mem := dMem
    have fRaw : f.regs.get? .x10 = some c.raw := (advance_other c.base 17 e .x5 .x10 (c.node + c.raw) (by decide) (by decide) (by decide)).trans eRaw
    let w := gateWord c p s
    let g := advanceRegister c.base 18 f .x5 w
    obtain ⟨load, gActive⟩ := fActive.readGate b absent (advance_known c.base 17 e .x5 _ (by decide))
      (outside.trans (Outside.same fMem))
    have gRaw : g.regs.get? .x10 = some c.raw := (advance_other c.base 18 f .x5 .x10 w (by decide) (by decide) (by decide)).trans fRaw
    let h := advanceRegister c.base 19 g .x6 1#64
    obtain ⟨constant, hActive⟩ := gActive.const b .x6 1#64 (r 6) 1 rfl
      (fun _ => rfl) (by decide) (by decide) rfl rfl (j := 20) rfl
    have hRaw : h.regs.get? .x10 = some c.raw := (advance_other c.base 19 g .x6 .x10 1#64 (by decide) (by decide) (by decide)).trans gRaw
    have hWord : h.regs.get? .x5 = some w :=
      (advance_other c.base 19 g .x6 .x5 1#64 (by decide) (by decide) (by decide)).trans
        (advance_known c.base 18 f .x5 w (by decide))
    have flag : h.regs.get? .x6 = some 1#64 := advance_known c.base 19 g .x6 1#64 (by decide)
    obtain ⟨u, finish, final, uMem, selected⟩ := gate_join b hActive hRaw hWord flag
    have hMem : h.mem = t.mem := fMem
    refine ⟨u, ?_, final, uMem.trans hMem, ?_⟩
    · simp only [gateSites, if_neg absent, List.cons_append, List.nil_append]
      exact .cons read (.cons branch (.cons readBase (.cons add (.cons load (.cons constant finish)))))
    · simpa only [if_neg absent] using selected

end Libp2p.Peer.RISCV64
