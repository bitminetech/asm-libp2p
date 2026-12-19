import Proofs.FanoutMaintainRISCV64Begin
import Models.FanoutMaintainRISCV64Calls
import Proofs.CandidatesRISCV64Equal
import Proofs.FanoutListRISCV64BoardExecute
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem Stable.scan (h : Stable p s t) (g : Candidates.RISCV64.OnBoard.Stable p t u) :
    Stable p s u := by
  refine ⟨?_,fun r pc next hk => g.registersPresent r (h.initialized r pc next hk),
    fun a ha => g.bytesPresent _ (h.mapped a ha)⟩
  intro r ok
  apply Eq.trans _ (h.registers r ok)
  apply g.registers
  cases r <;> first | rfl | contradiction

structure ScanAt (c : Call) (p : Mapping) (s t : Machine) (k : Word) (d : Nat := deficit c.a.q) : Prop extends Held c p s t d where
  pc : t.regs.get? .PC = some c.candidates
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some k
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list

theorem invokeScan (e : Boundary c p s) {k : Word} {q : Candidates.Request} {d : Nat}
    (h : ScanAt c p s t k d) (target : k = c.base+268 ∨ k = c.base+112)
    (which : q = initial c.a.q ∨ q = intake c.a.q)
    (rows : Candidates.Inputs (view p t).read64 (view p t).read32 c.a.peers c.a.column q)
    (hdr : Candidates.Transfer (view p t).read64 c.a.transfer q) :
    ∃ u, ScanRun c p k q t u ∧ At c p s u k d ∧
      u.regs.get? .x10 = some 0#64 ∧
      Except (view p t) (view p u) (Scanned c.a) ∧
      (view p u).read64 c.a.transfer = word (Candidates.reference q).length ∧
      Candidates.Contents (view p u).read32 c.a.list (Candidates.reference q) := by
  have valid : Candidates.Valid q := by
    have v := e.geometry.valid
    rcases which with rfl|rfl <;> exact ⟨v.capacity,v.strideMin,v.strideMax,v.strideAligned⟩
  have cnt : q.count = c.a.q.count := by rcases which with rfl|rfl <;> rfl
  have load : loadWord p t = (view p t).read64 := funext (readView p t)
  have peer : loadPeer p t = (view p t).read32 := funext (peerView p t)
  rw [← load,← peer] at rows
  rw [← load] at hdr
  have entry := e.scanEnvironment t q k h.stable h.frame h.pc h.stack h.link target
    h.peers h.column h.transfer h.list which valid rows hdr
  obtain ⟨u,ran,events,stable,pc,zero,⟨count,items,_⟩,foot⟩ :=
    Candidates.RISCV64.OnBoard.execute entry
  have apart (a : Word) (off : ¬Scanned c.a a) : u.mem.get? a.toNat = t.mem.get? a.toNat := by
    apply foot
    intro y hy same
    rw [e.flat] at same
    subst y
    apply off
    rcases hy with hl|hc
    · right
      rw [← cnt]
      exact containsBytes (p := c.a.list) (n := 4*q.count) hl
    · exact .inl (containsBytes (p := c.a.transfer) (n := 8) hc)
  have away : Except (view p t) (view p u) (Scanned c.a) := by
    intro x hx
    change ((p.view u).byteAt x) = (p.view t).byteAt x
    simp only [Placement.view,e.flat,apart x hx]
  have frame : Same c p s u := fun x hx off =>
    (apart x (fun h => off (.inr h.writes))).trans (h.frame x hx off)
  refine ⟨u,⟨entry,h.link,ran,events⟩,⟨⟨h.stable.scan stable,frame,h.saved.scanned e away⟩,
    pc,(stable.registers .x2 rfl).trans h.stack⟩,zero,away,?_,?_⟩
  · rw [← readView]
    exact count
  · intro j v eq
    rw [← peerView]
    exact items j v eq

end Libp2p.FanoutMaintain.RISCV64
