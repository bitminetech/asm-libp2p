import Proofs.PeerFindRISCV64Loop
import Proofs.PeerFindRISCV64Save
import Proofs.PeerFindRISCV64Finish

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

def headerTrace (base node size : Address) : List Event :=
  [plain base 14, plain base 15, reading base 16 size, plain base 17,
   reading base 18 (node + 1328), plain base 19, reading base 20 (node + 1336)]

theorem header {node query size out offset count : Address} {id : PeerID}
    (start : At l initial 14 s)
    (ptr : G.x2.get s = some sp) (spill : Saved l initial sp s 13)
    (root : G.x10.get s = some node) (q : G.x11.get s = some query)
    (len : G.x12.get s = some size) (output : G.x13.get s = some out)
    (length : Field l initial size 8 (idLength id))
    (base : Field l initial (node + 1328) 8 offset)
    (capacity : Field l initial (node + 1336) 8 count) :
    ∃ t, Segment l s t 7 (headerTrace l.base node size) ∧ At l initial 21 t ∧
      Live l initial sp node query out (node + offset) count id t := by
  obtain ⟨a,h15⟩ := start.move .x22 .x10 root rfl (sequential_eq _ 14 15 rfl)
  obtain ⟨b,h16⟩ := h15.move .x9 .x11 (x := query)
    (by rw [regStep_get]; exact q) rfl (sequential_eq _ 15 16 rfl)
  obtain ⟨c,h17⟩ := h16.ld .x18 .x12 0 (v := size)
    (by simp only [regStep_get]; exact len)
    (show size + (0#12).signExtend 64 = size by simp) rfl length.grant
    (length.kept h16.frame) (sequential_eq _ 16 17 rfl)
  obtain ⟨d,h18⟩ := h17.move .x21 .x13 (x := out)
    (by simp only [regStep_get]; exact output) rfl (sequential_eq _ 17 18 rfl)
  obtain ⟨e,h19⟩ := h18.ld .x19 .x22 1328 (v := node)
    (by simp only [regStep_get]; rfl)
    (show node + (1328#12).signExtend 64 = node + 1328 from rfl) rfl base.grant
    (base.kept h18.frame) (sequential_eq _ 18 19 rfl)
  obtain ⟨f,h20⟩ := h19.add .x19 .x19 .x22 (x := offset) (y := node)
    (by rw [regStep_get,if_pos rfl]) (by simp only [regStep_get]; rfl) rfl
    (sequential_eq _ 19 20 rfl)
  obtain ⟨g,h21⟩ := h20.ld .x20 .x22 1336 (v := node)
    (by simp only [regStep_get]; rfl)
    (show node + (1336#12).signExtend 64 = node + 1336 from rfl) rfl capacity.grant
    (capacity.kept h20.frame) (sequential_eq _ 20 21 rfl)
  refine ⟨_,(((((a.append b).append c).append d).append e).append f).append g,h21,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [regStep_get]; exact ptr
  · simp only [regStep_get]; rfl
  · simp only [regStep_get]; rfl
  · simp only [regStep_get]; rfl
  · simp only [regStep_get]; rfl
  · rw [BitVec.add_comm node offset]
    simp only [regStep_get]; rfl
  · rw [regStep_get,if_pos rfl]
  · intro k hk
    simp only [wordAt_reg]
    exact spill k hk

#print axioms header

end Libp2p.PeerFind.RISCV64
