import Proofs.ShellAddressRISCV64Control
import Proofs.PeerFindRISCV64Scalar

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

set_option maxRecDepth 6000

variable {m : LinuxMapping} {s : Machine} {base : Address} {i : Index}

open VarintLength.RISCV64 (DecodeProfile execute_relative_jump)
open Copy.RISCV64 (Peer applyPeers put_peers)

def go (b : Address) (j : Index) (dest : Address) (t : Machine) : Machine :=
  put (put (prepare b j t) .nextPC dest) .PC dest

def fall (b : Address) (j : Index) (t : Machine) : Machine :=
  put (prepare b j t) .PC (sequential b j)

theorem go_get (r : G) (dest : Address) :
    r.get (go base i dest s) = r.get s := by
  rw [go,G.putPC,G.putNext,prepare,G.putNext]

theorem fall_get (r : G) : r.get (fall base i s) = r.get s := by
  rw [fall,G.putPC,prepare,G.putNext]

theorem go_peers (dest : Address) (ps : List Peer) :
    go base i dest (applyPeers s ps) = applyPeers (go base i dest s) ps := by
  simp only [go,prepare,put_peers]

theorem fall_peers (ps : List Peer) :
    fall base i (applyPeers s ps) = applyPeers (fall base i s) ps := by
  simp only [fall,prepare,put_peers]

theorem FetchContext.start (ready : FetchContext m s base i) :
    (prepare base i s).regs.get? .PC = some (sitePC base i) :=
  (read_put_other s .nextPC .PC _ (by decide)).trans ready.pc

theorem FetchContext.jump (ready : FetchContext m s base i)
    (profile : DecodeProfile (prepare base i s)) (imm : BitVec 21) (dest : Address)
    (shape : (siteAt i).scalar = .JAL (imm,.Regidx 0))
    (target : sitePC base i + imm.signExtend 64 = dest)
    (even : Sail.BitVec.access dest 0 = 0#1) :
    fetchedStep base i s (go base i dest s) := by
  refine ready.retire ?_ dest (read_put _ _ _)
  rw [shape]
  exact execute_relative_jump _ _ _ _ imm ready.start (read_put _ _ _) target even profile

theorem FetchContext.beqz (ready : FetchContext m s base i)
    (profile : DecodeProfile (prepare base i s)) (r : G) (imm : BitVec 13) (dest : Address)
    {v : Address} (known : r.get s = some v)
    (shape : (siteAt i).scalar = .BTYPE (imm,.Regidx 0,r.idx,.BEQ))
    (target : sitePC base i + imm.signExtend 64 = dest)
    (even : Sail.BitVec.access dest 0 = 0#1) :
    fetchedStep base i s (if v = 0 then go base i dest s else fall base i s) := by
  have step := ShellAddress.RISCV64.execBranch _ _ _ true _ _ _ dest imm ready.start
    (r.prepared known base i) (zero_read _) target even profile.compressed
  by_cases z : v = 0
  · rw [if_pos z]
    refine ready.retire ?_ dest (read_put _ _ _)
    rw [shape]
    simp only [z,ite_true] at step
    exact step
  · rw [if_neg z]
    refine ready.retire ?_ (sequential base i) (read_put _ _ _)
    rw [shape]
    simp [beq_iff_eq] at step
    rw [if_neg (show v ≠ 0#64 from z)] at step
    exact step

theorem FetchContext.ret (ready : FetchContext m s base 65)
    (profile : DecodeProfile (prepare base 65 s)) {dest : Address}
    (known : G.x1.get s = some dest) (even : Sail.BitVec.access dest 0 = 0#1) :
    fetchedStep base 65 s (go base 65 dest s) := by
  have link : (prepare base 65 s).regs.get? .x1 = some dest :=
    (G.x1.putNext s _).trans known
  exact ready.retire (MplexHeader.RISCV64.execute_saved_return _ dest _ link (read_put _ _ _)
    even profile.compressed profile.noLandingPads) dest (read_put _ _ _)

#print axioms FetchContext.beqz
#print axioms FetchContext.ret

end Libp2p.PeerFind.RISCV64
