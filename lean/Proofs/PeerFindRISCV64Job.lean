import Proofs.PeerFindRISCV64Pair

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}

def jobTrace (base sp : Address) : List Event :=
  [writing base 29 (slot sp 16), plain base 30, writing base 31 (slot sp 14),
   writing base 32 (slot sp 15), writing base 33 (slot sp 17), writing base 34 (slot sp 18),
   writing base 35 (slot sp 19), writing base 36 (slot sp 20)]

set_option maxHeartbeats 1200000 in
theorem writeJob {left query : Address} {x y : PeerID}
    (start : At l initial 29 s) (stack : Stack l initial sp)
    (ptr : G.x2.get s = some sp) (a : G.x10.get s = some left)
    (ll : G.x11.get s = some (idLength x)) (b : G.x12.get s = some query)
    (rr : G.x13.get s = some (idLength y)) (cap : G.x5.get s = some 48) :
    ∃ t, Segment l s t 8 (jobTrace l.base sp) ∧ At l initial 37 t ∧ Preserved l sp s t ∧
      G.x10.get t = some left ∧ G.x12.get t = some query ∧ JobReady l t sp x y := by
  obtain ⟨s30,p29,h30,c29⟩ := start.writeSlot stack
    ptr 16 (by decide) G.x5.idx (48)
    (fun _ same => G.x5.prepared ((G.x5.same same).trans
      cap) _ _)
    rfl rfl (sequential_eq _ 29 30 rfl)
  obtain ⟨p30,h31⟩ := h30.constant .x5 48 rfl (sequential_eq _ 30 31 rfl)
  obtain ⟨s32,p31,h32,c31⟩ := h31.writeSlot stack
    (by simp only [regStep_get,c29.regs]; exact ptr) 14 (by decide) G.x5.idx (48)
    (fun _ same => G.x5.prepared ((G.x5.same same).trans
      (by rw [regStep_get,if_pos rfl]; rfl)) _ _)
    rfl rfl (sequential_eq _ 31 32 rfl)
  obtain ⟨s33,p32,h33,c32⟩ := h32.writeSlot stack
    (by simp only [c31.regs,regStep_get,c29.regs]; exact ptr) 15 (by decide) (.Regidx 0) (0)
    (fun _ _ => zero_read _)
    rfl rfl (sequential_eq _ 32 33 rfl)
  obtain ⟨s34,p33,h34,c33⟩ := h33.writeSlot stack
    (by simp only [c32.regs,c31.regs,regStep_get,c29.regs]; exact ptr) 17 (by decide) (.Regidx 0) (0)
    (fun _ _ => zero_read _)
    rfl rfl (sequential_eq _ 33 34 rfl)
  obtain ⟨s35,p34,h35,c34⟩ := h34.writeSlot stack
    (by simp only [c33.regs,c32.regs,c31.regs,regStep_get,c29.regs]; exact ptr) 18 (by decide) G.x11.idx (idLength x)
    (fun _ same => G.x11.prepared ((G.x11.same same).trans
      (by simp only [c33.regs,c32.regs,c31.regs,regStep_get,c29.regs]; exact ll)) _ _)
    rfl rfl (sequential_eq _ 34 35 rfl)
  obtain ⟨s36,p35,h36,c35⟩ := h35.writeSlot stack
    (by simp only [c34.regs,c33.regs,c32.regs,c31.regs,regStep_get,c29.regs]; exact ptr) 19 (by decide) G.x13.idx (idLength y)
    (fun _ same => G.x13.prepared ((G.x13.same same).trans
      (by simp only [c34.regs,c33.regs,c32.regs,c31.regs,regStep_get,c29.regs]; exact rr)) _ _)
    rfl rfl (sequential_eq _ 35 36 rfl)
  obtain ⟨s37,p36,h37,c36⟩ := h36.writeSlot stack
    (by simp only [c35.regs,c34.regs,c33.regs,c32.regs,c31.regs,regStep_get,c29.regs]; exact ptr) 20 (by decide) (.Regidx 0) (0)
    (fun _ _ => zero_read _)
    rfl rfl (sequential_eq _ 36 37 rfl)
  have kept30 : Preserved l sp s30 (regStep l.base 30 .x5 ((48#12).signExtend 64) s30) := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro r hr
    rw [regStep_get,if_neg (by intro eq; subst r; contradiction)]
  have all := (((((((p29.append p30).append p31).append p32).append p33).append p34).append p35).append p36)
  have keep := ((((((((c29.preserve (by decide)).trans kept30).trans (c31.preserve (by decide))).trans (c32.preserve (by decide))).trans (c33.preserve (by decide))).trans (c34.preserve (by decide))).trans (c35.preserve (by decide))).trans (c36.preserve (by decide)))
  refine ⟨_,all,h37,keep,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [c36.regs,c35.regs,c34.regs,c33.regs,c32.regs,c31.regs,c29.regs,regStep_get]
    exact a
  · simp only [c36.regs,c35.regs,c34.regs,c33.regs,c32.regs,c31.regs,c29.regs,regStep_get]
    exact b
  · rw [c36.other 14 (by decide) (by decide),
      c35.other 14 (by decide) (by decide),
      c34.other 14 (by decide) (by decide),
      c33.other 14 (by decide) (by decide),
      c32.other 14 (by decide) (by decide),
      c31.value]
  · rw [c36.other 15 (by decide) (by decide),
      c35.other 15 (by decide) (by decide),
      c34.other 15 (by decide) (by decide),
      c33.other 15 (by decide) (by decide),
      c32.value]
  · rw [c36.other 16 (by decide) (by decide),
      c35.other 16 (by decide) (by decide),
      c34.other 16 (by decide) (by decide),
      c33.other 16 (by decide) (by decide),
      c32.other 16 (by decide) (by decide),
      c31.other 16 (by decide) (by decide),
      wordAt_reg,
      c29.value]
  · rw [c36.other 17 (by decide) (by decide),
      c35.other 17 (by decide) (by decide),
      c34.other 17 (by decide) (by decide),
      c33.value]
  · rw [c36.other 18 (by decide) (by decide),
      c35.other 18 (by decide) (by decide),
      c34.value]
  · rw [c36.other 19 (by decide) (by decide),
      c35.value]

#print axioms writeJob

end Libp2p.PeerFind.RISCV64
