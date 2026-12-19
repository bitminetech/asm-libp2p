import Proofs.GossipPeerDownView
import Proofs.IdxFindRISCV64Ops
import Proofs.GossipPeerDownRISCV64Ops

noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem loadStore {x y : Word} (e : Boundary c p s) (w : c.writable x)
    (k : c.readable y 8) (v : Word) :
    loadWord p (storeWord p t x v) y = writeView (loadWord p t) x v y := by
  unfold writeView
  split
  · subst y; exact mapped_saved_word p t x v (e.contiguous x w)
  · rename_i ne
    exact mapped_outside_word p t (p.physical x) v y
      (fun i hi j hj => e.isolated _ w _ k (Ne.symm ne) j hj i hi)

theorem writes (e : Boundary c p s) : Writes c.a (loadWord p) (storeWord p) :=
  ⟨fun _ _ _ hx _ hy => loadStore e (.inr hx) ⟨rfl,.inr (.inl hy)⟩ _⟩

end Libp2p.GossipPeerDown.RISCV64
