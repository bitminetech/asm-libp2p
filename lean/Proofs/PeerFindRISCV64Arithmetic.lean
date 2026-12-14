import Proofs.PeerFindRISCV64Segment

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {i j : Index}

theorem At.addi (h : At l initial i s) (d r : G) (imm : BitVec 12) {x : Address}
    (arg : r.get s = some x) (shape : (siteAt i).scalar = .ITYPE (imm,r.idx,d.idx,.ADDI))
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d (x + imm.signExtend 64) s) 1 [plain l.base i] ∧
      At l initial j (regStep l.base i d (x + imm.signExtend 64) s) :=
  h.reg (by simp [noMemory, shape]) d _ next fun _ same code =>
    code.addi r d imm ((r.same same).trans arg) shape

theorem At.constant (h : At l initial i s) (d : G) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,d.idx,.ADDI))
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d (imm.signExtend 64) s) 1 [plain l.base i] ∧
      At l initial j (regStep l.base i d (imm.signExtend 64) s) :=
  h.reg (by simp [noMemory, shape]) d _ next fun _ _ code => code.constant d imm shape

theorem At.move (h : At l initial i s) (d r : G) {x : Address}
    (arg : r.get s = some x) (shape : (siteAt i).scalar = .RTYPE (r.idx,.Regidx 0,d.idx,.ADD))
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d x s) 1 [plain l.base i] ∧ At l initial j (regStep l.base i d x s) :=
  h.reg (by simp [noMemory, shape]) d _ next fun _ same code =>
    code.move r d ((r.same same).trans arg) shape

theorem At.add (h : At l initial i s) (d r q : G) {x y : Address}
    (left : r.get s = some x) (right : q.get s = some y)
    (shape : (siteAt i).scalar = .RTYPE (q.idx,r.idx,d.idx,.ADD))
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d (x + y) s) 1 [plain l.base i] ∧ At l initial j (regStep l.base i d (x + y) s) :=
  h.reg (by simp [noMemory, shape]) d _ next fun _ same code =>
    code.add r q d ((r.same same).trans left) ((q.same same).trans right) shape

theorem At.sub (h : At l initial i s) (d r q : G) {x y : Address}
    (left : r.get s = some x) (right : q.get s = some y)
    (shape : (siteAt i).scalar = .RTYPE (q.idx,r.idx,d.idx,.SUB))
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d (x - y) s) 1 [plain l.base i] ∧ At l initial j (regStep l.base i d (x - y) s) :=
  h.reg (by simp [noMemory, shape]) d _ next fun _ same code =>
    code.sub r q d ((r.same same).trans left) ((q.same same).trans right) shape

theorem At.jump (h : At l initial i s) (imm : BitVec 21)
    (shape : (siteAt i).scalar = .JAL (imm,.Regidx 0))
    (target : sitePC l.base i + imm.signExtend 64 = sitePC l.base j) :
    Segment l s (go l.base i (sitePC l.base j) s) 1 [plain l.base i] ∧
      At l initial j (go l.base i (sitePC l.base j) s) := by
  refine ⟨h.scalar (by simp [noMemory,shape]) (go l.base i (sitePC l.base j))
    (fun _ _ => go_peers _ _) ?_, h.code,h.frame.jump _ _ _,read_put _ _ _⟩
  intro u _ stable code
  exact code.jump (h.code.boundary.profile _ (stable.stage _ _)) imm _ shape target
    (sitePC_even h.code.even j)

theorem At.take (h : At l initial i s) (r : G) (imm : BitVec 13)
    (known : r.get s = some 0) (shape : (siteAt i).scalar = .BTYPE (imm,.Regidx 0,r.idx,.BEQ))
    (target : sitePC l.base i + imm.signExtend 64 = sitePC l.base j) :
    Segment l s (go l.base i (sitePC l.base j) s) 1 [plain l.base i] ∧
      At l initial j (go l.base i (sitePC l.base j) s) := by
  refine ⟨h.scalar (by simp [noMemory,shape]) (go l.base i (sitePC l.base j))
    (fun _ _ => go_peers _ _) ?_, h.code,h.frame.jump _ _ _,read_put _ _ _⟩
  intro u same stable code
  have a := code.beqz (h.code.boundary.profile _ (stable.stage _ _)) r imm _
    ((r.same same).trans known) shape target (sitePC_even h.code.even j)
  rw [if_pos rfl] at a
  exact a

theorem At.skip (h : At l initial i s) (r : G) (imm : BitVec 13) (dest : Index)
    {v : Address} (known : r.get s = some v) (nonzero : v ≠ 0)
    (shape : (siteAt i).scalar = .BTYPE (imm,.Regidx 0,r.idx,.BEQ))
    (target : sitePC l.base i + imm.signExtend 64 = sitePC l.base dest)
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (fall l.base i s) 1 [plain l.base i] ∧ At l initial j (fall l.base i s) := by
  refine ⟨h.scalar (by simp [noMemory,shape]) (fall l.base i)
    (fun _ _ => fall_peers _) ?_, h.code,h.frame.next _ _,?_⟩
  · intro u same stable code
    have a := code.beqz (h.code.boundary.profile _ (stable.stage _ _)) r imm _
      ((r.same same).trans known) shape target (sitePC_even h.code.even dest)
    rw [if_neg nonzero] at a
    exact a
  · rw [fall,read_put,next]

#print axioms At.take
#print axioms At.skip

end Libp2p.PeerFind.RISCV64
