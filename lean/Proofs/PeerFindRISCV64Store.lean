import Proofs.TopicTidyRISCV64Steps
import Proofs.VarintLengthRISCV64Concurrency
import Proofs.PeerFindRISCV64Scalar

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

set_option maxRecDepth 6000

variable {m : LinuxMapping} {s : Machine} {base : Address} {i : Index}

open VarintLength.RISCV64 (patchWord OrdinaryWordWrite patchWord_commute_peers)
open Copy.RISCV64 (Peer applyPeers put_peers)

def storeStep (b : Address) (j : Index) (phys value : Address) (t : Machine) : Machine :=
  put (patchWord (prepare b j t) phys value) .PC (sequential b j)

theorem storeStep_get (r : G) (phys value : Address) :
    r.get (storeStep base i phys value s) = r.get s := by
  rw [storeStep,G.putPC]
  exact (r.same (t := prepare base i s) rfl).trans (r.putNext _ _)

theorem storeStep_pc (phys value : Address) :
    (storeStep base i phys value s).regs.get? .PC = some (sequential base i) :=
  read_put _ _ _

theorem storeStep_peers (phys value : Address) (ps : List Peer)
    (apart : ∀ w ∈ ps, ∀ n < 8, w.1 ≠ phys + BitVec.ofNat 64 n) :
    storeStep base i phys value (applyPeers s ps) =
      applyPeers (storeStep base i phys value s) ps := by
  have h : patchWord (applyPeers (prepare base i s) ps) phys value =
      applyPeers (patchWord (prepare base i s) phys value) ps :=
    patchWord_commute_peers _ _ _ _ apart
  unfold storeStep
  rw [show prepare base i (applyPeers s ps) = applyPeers (prepare base i s) ps
    from put_peers _ _ _ _, h]
  exact put_peers _ _ _ _

theorem FetchContext.sd (ready : FetchContext m s base i) (src : regidx)
    (off : BitVec 12) {sp a phys value : Address} (stack : G.x2.get s = some sp)
    (known : (rX_bits src).run (prepare base i s) = .ok value (prepare base i s))
    (shape : (siteAt i).scalar = .STORE (off,src,.Regidx 2,8))
    (sum : sp + off.signExtend 64 = a)
    (grant : OrdinaryWordWrite (prepare base i s) a phys) (aligned : a.toNat % 8 = 0) :
    fetchedStep base i s (storeStep base i phys value s) := by
  have wr := MplexHeader.RISCV64.stack_write_from_RAM (word := value) grant aligned
    ((G.x2.putNext s _).trans stack) sum
  have effect := QEvent.RISCV64.execute_store_value _ _ value src _ off known wr
  refine ready.retire ?_ (sequential base i) ?_
  · rw [shape]
    exact effect
  · exact read_put s .nextPC _

theorem FetchContext.output (ready : FetchContext m s base 49) {a phys value : Address}
    (pointer : G.x21.get s = some a) (known : G.x10.get s = some value)
    (grant : OrdinaryWordWrite (prepare base 49 s) a phys) (aligned : a.toNat % 8 = 0) :
    fetchedStep base 49 s (storeStep base 49 phys value s) := by
  have wr := TopicTidy.RISCV64.wordStoreRAM value grant aligned (G.x21.prepared pointer base 49)
  have effect := QEvent.RISCV64.execute_store_value _ _ value _ _ 0
    (G.x10.prepared known base 49) wr
  exact ready.retire effect (sequential base 49) (read_put s .nextPC _)

#print axioms FetchContext.sd
#print axioms FetchContext.output

end Libp2p.PeerFind.RISCV64
