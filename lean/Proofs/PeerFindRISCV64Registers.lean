import Models.PeerFindRISCV64Registers
import Proofs.PeerFindRISCV64Call

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs put_peers)

theorem G.read (r : G) {s : Machine} {v : Address} (known : r.get s = some v) :
    (rX_bits r.idx).run s = .ok v s := by
  have answer : (LeanRV64D.readReg r.reg).run s = .ok (r.cast v) s := by
    apply run_read
    cases r <;> exact known
  cases r <;>
    simp [G.idx,G.index,G.reg,G.cast,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] at answer ⊢ <;>
      exact answer

theorem G.write (r : G) (s : Machine) (v : Address) :
    (wX_bits r.idx v).run s = .ok () (r.set s v) := by cases r <;> rfl

theorem G.putNext (r : G) (s : Machine) (a : Address) :
    r.get (put s .nextPC a) = r.get s := by cases r <;> apply read_put_other <;> decide

theorem G.putPC (r : G) (s : Machine) (a : Address) :
    r.get (put s .PC a) = r.get s := by cases r <;> apply read_put_other <;> decide

theorem G.keepNext (r : G) (s : Machine) (v : Address) :
    (r.set s v).regs.get? .nextPC = s.regs.get? .nextPC :=
  read_put_other _ _ _ _ (by cases r <;> decide)

theorem G.after (r q : G) (s : Machine) (v : Address) :
    q.get (r.set s v) = if q = r then some v else q.get s := by
  by_cases eq : q = r
  · subst q
    rw [if_pos rfl]
    have h := read_put s r.reg (r.cast v)
    cases r <;> exact h
  · rw [if_neg eq]
    have other : q.reg ≠ r.reg := by cases q <;> cases r <;> first | decide | contradiction
    have h := read_put_other s r.reg q.reg (r.cast v) other
    cases q <;> cases r <;> exact h

theorem G.same (r : G) {s t : Machine} (regs : s.regs = t.regs) :
    r.get s = r.get t := by cases r <;> simp only [G.get,regs]

theorem G.peers (r : G) (s : Machine) (v : Address) (peers : List Peer) :
    r.set (applyPeers s peers) v = applyPeers (r.set s v) peers :=
  put_peers _ _ _ _

def regStep (base : Address) (i : Index) (dst : G) (value : Address) (s : Machine) :=
  put (dst.set (prepare base i s) value) .PC (sequential base i)

theorem regStep_get (base : Address) (i : Index) (dst r : G) (value : Address) (s : Machine) :
    r.get (regStep base i dst value s) = if r = dst then some value else r.get s := by
  rw [regStep,G.putPC,G.after,prepare,G.putNext]

theorem regStep_pc (base : Address) (i : Index) (dst : G) (value : Address) (s : Machine) :
    (regStep base i dst value s).regs.get? .PC = some (sequential base i) := read_put _ _ _

theorem regStep_peers (base : Address) (i : Index) (dst : G) (v : Address) (s : Machine)
    (peers : List Peer) : regStep base i dst v (applyPeers s peers) =
      applyPeers (regStep base i dst v s) peers := by
  simp only [regStep,prepare,G.peers,put_peers]

#print axioms G.after
#print axioms G.read
end Libp2p.PeerFind.RISCV64
