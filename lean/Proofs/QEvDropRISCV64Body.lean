import Proofs.QEvDropRISCV64Control

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem execute_add (s after : Machine) (rs2 rs1 dst : regidx) (x y : Address)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

def body (c : Call) (cursor : Nat) : List Observation :=
  [wrapperEvent c 8, wrapperEvent c 9 (some (false, c.queue (partOffset + cursor), 8)),
   wrapperEvent c 10, wrapperEvent c 11, wrapperEvent c 12]

theorem scanBody (e : Entry c p s) {cursor n size : Nat}
    (h : LoopAt c p s t 8 cursor (n+1)) (aligned : cursor % 8 = 0)
    (room : cursor + 8 ≤ capacity)
    (sizeWord : mappedBytes (p.view s) (c.queue (partOffset + cursor)) 8 = BitVec.ofNat 64 size) :
    ∃ u, ClosedRun c p t ((body c cursor).map Sum.inl) u ∧ LoopAt c p s u 6 (cursor + size) n := by
  let addr := c.queue (partOffset + cursor)
  let a := advanceRegister c.base 8 t .x5 addr
  have step8 : ClosedStep c p 8 (wrapperEvent c 8) t a := by
    refine ClosedStep.writeRegister e h.site.stable h.site.loaded 8 h.site.pc .x5 _ (by decide) rfl ?_
    intro m eq
    refine execute_add m _ (.Regidx 13) (.Regidx 15) (.Regidx 5) (c.queue partOffset)
      (BitVec.ofNat 64 cursor) (read15 m _ (read_prepared eq (by decide) h.part))
      (read13 m _ (read_prepared eq (by decide) h.position)) ?_
    unfold Call.queue
    rw [VarintLength.RISCV64.address_offset]
    rfl
  have at9 : AtSite c p s a 9 := h.site.register _ _ rfl rfl
  have ptr : a.regs.get? .x5 = some addr := updated _ (by decide)
  have span : Span c.state addr 8 := stateSpan e.stateValid _ (by omega)
  have data : mappedBytes (p.view a) addr 8 = BitVec.ofNat 64 size := (h.mem.state e span).trans sizeWord
  let b := advanceRegister c.base 9 a .x5 (BitVec.ofNat 64 size)
  have step9 : ClosedStep c p 9 (wrapperEvent c 9 (some (false,addr,8))) a b := by
    refine ClosedStep.load e at9.stable at9.loaded 9 at9.pc .x5 _ id (by decide)
      (.Regidx 5) (.Regidx 5) 0 rfl addr _ (BitVec.add_zero _) (.inr (.inr (.inr span)))
      (aligned_offset _ (partOffset + cursor) e.stateAligned (by unfold partOffset; omega))
      data ⟨c.state,by simp [Call.regions],span⟩
      (fun m eq => read5 m _ (read_prepared eq (by decide) ptr)) (fun _ => rfl) ?_
    change wrapperEvent c 9 ((a.regs.get? .x5).map fun v => (false,v,8)) = _
    rw [ptr]; rfl
  have at10 : AtSite c p s b 10 := at9.register _ _ rfl rfl
  have length : b.regs.get? .x5 = some (BitVec.ofNat 64 size) := updated _ (by decide)
  have pos : b.regs.get? .x13 = some (BitVec.ofNat 64 cursor) := by
    simpa (disch := decide) only [b,a,advanceRegister,prepare,read_put_other] using h.position
  let d := advanceRegister c.base 10 b .x13 (BitVec.ofNat 64 (cursor + size))
  have step10 : ClosedStep c p 10 (wrapperEvent c 10) b d := by
    refine ClosedStep.writeRegister e at10.stable at10.loaded 10 at10.pc .x13 _ (by decide) rfl ?_
    intro m eq
    refine execute_add m _ (.Regidx 5) (.Regidx 13) (.Regidx 13) _ _
      (read13 m _ (read_prepared eq (by decide) pos)) (read5 m _ (read_prepared eq (by decide) length)) ?_
    rw [← BitVec.ofNat_add]
    rfl
  have at11 : AtSite c p s d 11 := at10.register _ _ rfl rfl
  have left : d.regs.get? .x11 = some (BitVec.ofNat 64 (n+1)) := by
    simpa (disch := decide) only [d,b,a,advanceRegister,prepare,read_put_other] using h.left
  let f := advanceRegister c.base 11 d .x11 (BitVec.ofNat 64 n)
  have step11 : ClosedStep c p 11 (wrapperEvent c 11) d f := by
    refine ClosedStep.writeRegister e at11.stable at11.loaded 11 at11.pc .x11 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) (-1) (BitVec.ofNat 64 (n+1))
      (read11 m _ (read_prepared eq (by decide) left)) ?_
    have dec : BitVec.ofNat 64 (n+1) + (-1#64) = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    change (wX_bits (.Regidx 11) (BitVec.ofNat 64 (n+1) + (-1#64))).run m = _
    rw [dec]
    rfl
  have at12 : AtSite c p s f 12 := at11.register _ _ rfl rfl
  obtain ⟨u,back⟩ := again e at12
  refine ⟨u,register_chain step8 (register_chain step9 (register_chain step10
    (register_chain step11 (register_chain back.edge (.done _))))), LoopAt.flow ?_ back⟩
  refine ⟨at12,?_,?_,updated _ (by decide),?_,?_,?_,h.mem⟩
  · simpa (disch := decide) only [f,d,b,a,advanceRegister,prepare,read_put_other] using h.stack
  · simpa (disch := decide) only [f,d,b,a,advanceRegister,prepare,read_put_other] using h.queue
  · simp (disch := decide) only [f,d,advanceRegister,prepare,read_put_other,read_put]
  · simpa (disch := decide) only [f,d,b,a,advanceRegister,prepare,read_put_other] using h.limit
  · simpa (disch := decide) only [f,d,b,a,advanceRegister,prepare,read_put_other] using h.part

end Libp2p.QEvDrop.RISCV64
