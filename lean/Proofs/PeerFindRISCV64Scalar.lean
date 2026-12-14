import Proofs.PeerFindRISCV64Registers

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

set_option maxRecDepth 6000

variable {m : LinuxMapping} {s : Machine} {base : Address} {i : Index}

theorem FetchContext.writeG (ready : FetchContext m s base i) (d : G) (v : Address)
    (effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run (prepare base i s) =
      .ok (.Retire_Success ()) (d.set (prepare base i s) v)) :
    fetchedStep base i s (regStep base i d v s) :=
  ready.retire effect _ ((d.keepNext _ _).trans (read_put _ _ _))

theorem G.prepared (r : G) {v : Address} (known : r.get s = some v) (b : Address) (j : Index) :
    (rX_bits r.idx).run (prepare b j s) = .ok v (prepare b j s) :=
  r.read ((r.putNext _ _).trans known)

theorem zero_read (t : Machine) : (rX_bits (.Regidx 0)).run t = .ok 0#64 t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, zero_reg]
  rfl

theorem FetchContext.addi (ready : FetchContext m s base i) (r d : G) (imm : BitVec 12)
    {v : Address} (known : r.get s = some v)
    (shape : (siteAt i).scalar = .ITYPE (imm,r.idx,d.idx,.ADDI)) :
    fetchedStep base i s (regStep base i d (v + imm.signExtend 64) s) := by
  apply ready.writeG
  rw [shape]
  change (execute_ITYPE imm r.idx d.idx .ADDI).run _ = _
  simp only [execute_ITYPE,run_bind,run_pure,r.prepared known base i,d.write,RETIRE_SUCCESS]
  rfl

theorem FetchContext.constant (ready : FetchContext m s base i) (d : G) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,d.idx,.ADDI)) :
    fetchedStep base i s (regStep base i d (imm.signExtend 64) s) := by
  apply ready.writeG
  rw [shape]
  change (execute_ITYPE imm (.Regidx 0) d.idx .ADDI).run _ = _
  simp only [execute_ITYPE,run_bind,run_pure,zero_read,BitVec.zero_add,d.write,RETIRE_SUCCESS]
  rfl

theorem FetchContext.move (ready : FetchContext m s base i) (r d : G)
    {v : Address} (known : r.get s = some v)
    (shape : (siteAt i).scalar = .RTYPE (r.idx,.Regidx 0,d.idx,.ADD)) :
    fetchedStep base i s (regStep base i d v s) := by
  apply ready.writeG
  rw [shape]
  change (execute_RTYPE r.idx (.Regidx 0) d.idx .ADD).run _ = _
  simp only [execute_RTYPE,run_bind,run_pure,zero_read,r.prepared known base i,
    BitVec.zero_add,d.write,RETIRE_SUCCESS]

theorem FetchContext.add (ready : FetchContext m s base i) (r q d : G)
    {x y : Address} (left : r.get s = some x) (right : q.get s = some y)
    (shape : (siteAt i).scalar = .RTYPE (q.idx,r.idx,d.idx,.ADD)) :
    fetchedStep base i s (regStep base i d (x + y) s) := by
  apply ready.writeG
  rw [shape]
  change (execute_RTYPE q.idx r.idx d.idx .ADD).run _ = _
  simp only [execute_RTYPE,run_bind,run_pure,r.prepared left base i,
    q.prepared right base i,d.write,RETIRE_SUCCESS]

theorem FetchContext.sub (ready : FetchContext m s base i) (r q d : G)
    {x y : Address} (left : r.get s = some x) (right : q.get s = some y)
    (shape : (siteAt i).scalar = .RTYPE (q.idx,r.idx,d.idx,.SUB)) :
    fetchedStep base i s (regStep base i d (x - y) s) := by
  apply ready.writeG
  rw [shape]
  change (execute_RTYPE q.idx r.idx d.idx .SUB).run _ = _
  simp only [execute_RTYPE,run_bind,run_pure,r.prepared left base i,
    q.prepared right base i,d.write,RETIRE_SUCCESS]

#print axioms FetchContext.sub
#print axioms FetchContext.addi

end Libp2p.PeerFind.RISCV64
