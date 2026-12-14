import Proofs.OutDropRISCV64Control

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem observedLoad {src dst : regidx} {imm : BitVec 12} {pointer address : Address}
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (read : (rX_bits src).run t = .ok pointer t)
    (addr : pointer + sign_extend (m := 64) imm = address)
    (data : (wrapperEvent c i).data = [⟨address,8,false⟩]) :
    observed c i t = wrapperEvent c i := by
  unfold observed
  rw [instruction]
  simp only [read, addr]
  rw [show Int.toNat 8 = 8 by decide, ← data]
  rfl

theorem observedStore {src dst : regidx} {imm : BitVec 12} {pointer address : Address}
    (instruction : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (read : (rX_bits dst).run t = .ok pointer t)
    (addr : pointer + sign_extend (m := 64) imm = address)
    (data : (wrapperEvent c i).data = [⟨address,8,true⟩]) :
    observed c i t = wrapperEvent c i := by
  unfold observed
  rw [instruction]
  simp only [read, addr]
  rw [show Int.toNat 8 = 8 by decide, ← data]
  rfl

structure Head (c : Call) (p : Placement) (s t : Machine) (i : Fin 30) : Prop where
  site : AtSite c p s t i
  link : t.regs.get? .x1 = some c.returnPC
  stack : t.regs.get? .x2 = some c.stack
  count : t.regs.get? .x5 = some c.countWord
  length : t.regs.get? .x6 = some c.lengthWord
  capacity : t.regs.get? .x7 = some 768#64
  state : t.regs.get? .x11 = some c.state
  mem : t.mem = s.mem

theorem Head.flow (h : Head c p s t i) (edge : Flow c p s t u i j) : Head c p s u j :=
  ⟨edge.active, (edge.regs _ (by decide) (by decide)).trans h.link,
    (edge.regs _ (by decide) (by decide)).trans h.stack,
    (edge.regs _ (by decide) (by decide)).trans h.count,
    (edge.regs _ (by decide) (by decide)).trans h.length,
    (edge.regs _ (by decide) (by decide)).trans h.capacity,
    (edge.regs _ (by decide) (by decide)).trans h.state, edge.mem.trans h.mem⟩

def path (c : Call) (is : List (Fin 30)) := is.map (wrapperEvent c)

theorem loads (e : Entry c p s) :
    ∃ t, ClosedPath c p (path c [0,1,2]) s t ∧ Head c p s t 3 := by
  let a := advanceRegister c.base 0 s .x5 c.countWord
  let d := advanceRegister c.base 1 a .x6 c.lengthWord
  let v := advanceRegister c.base 2 d .x7 768#64
  have entry := e.initial
  have first : ClosedStep c p 0 s a := by
    refine ClosedStep.load e entry.stable entry.loaded 0 entry.pc .x5 _ id (by decide)
      (.Regidx 10) (.Regidx 5) 0 rfl c.input _ (BitVec.add_zero _) (.inl rfl)
      e.inputAligned e.countMemory ⟨c.argument, by simp [Call.regions], ?_⟩
      (fun m eq => read10 m _ (read_prepared eq (by decide) e.countArg)) (fun _ => rfl) ?_
    · exact fun i hi => region_contains_offset _ e.argumentValid i hi
    · exact observedLoad (dst := .Regidx 5) (imm := 0) rfl (read10 s _ e.countArg) (BitVec.add_zero _) rfl
  have live : AtSite c p s a 1 := entry.register _ _ rfl rfl
  have arg : a.regs.get? .x11 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans e.stateArg
  have second : ClosedStep c p 1 a d := by
    refine ClosedStep.load e live.stable live.loaded 1 live.pc .x6 _ id (by decide)
      (.Regidx 11) (.Regidx 6) 0 rfl c.state _ (BitVec.add_zero _) (.inr (.inl rfl))
      e.stateAligned e.lengthMemory ⟨c.buffer, by simp [Call.regions], spanHeader e.bufferValid⟩
      (fun m eq => read11 m _ (read_prepared eq (by decide) arg)) (fun _ => rfl) ?_
    exact observedLoad (dst := .Regidx 6) (imm := 0) rfl (read11 a _ arg) (BitVec.add_zero _) rfl
  have here : AtSite c p s d 2 := live.register _ _ rfl rfl
  have third : ClosedStep c p 2 d v := by
    refine ClosedStep.writeRegister e here.stable here.loaded 2 here.pc .x7 _ (by decide) rfl ?_
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 7) 768 0#64 rfl rfl
  refine ⟨v, register_chain first (register_chain second (register_chain third (.done _))),
    here.register _ _ rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa (disch := decide) only [v, d, a, advanceRegister, prepare, read_put_other] using e.link
  · simpa (disch := decide) only [v, d, a, advanceRegister, prepare, read_put_other] using e.stackReg
  · simp (disch := decide) only [v, d, a, advanceRegister, prepare, read_put_other, read_put]
  · simp (disch := decide) only [v, d, advanceRegister, prepare, read_put_other, read_put]
  · exact advancedReg _ (by decide)
  · simpa (disch := decide) only [v, d, a, advanceRegister, prepare, read_put_other] using e.stateArg

theorem checked (e : Entry c p s) (valid : accepts c.length c.count) :
    ∃ t, ClosedPath c p (path c [0,1,2,3,4]) s t ∧ Head c p s t 5 := by
  obtain ⟨a, first, h⟩ := loads e
  obtain ⟨d, check⟩ := checkLength e h.site h.capacity h.length
  rw [if_neg (Nat.not_lt_of_ge valid.2)] at check
  have ready := h.flow check
  obtain ⟨v, take⟩ := checkCount e ready.site ready.length ready.count
  rw [if_neg (Nat.not_lt_of_ge valid.1)] at take
  exact ⟨v, first.concat (register_chain check.edge (register_chain take.edge (.done _))), ready.flow take⟩

end Libp2p.OutDrop.RISCV64
