import Proofs.PeerConnsRISCV64RAM
import Proofs.PeerFindRISCV64Scalar

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

set_option maxRecDepth 6000

variable {m : LinuxMapping} {s : Machine} {base : Address} {i : Index}

open Copy.RISCV64 (UserRAM)
open PeerConns.RISCV64 (field_vmem_from_RAM phase_vmem_from_RAM)

structure Readable (mapping : LinuxMapping) (t : Machine) (a : Address) (width : Nat) : Prop where
  mode : UserRAM t
  ram : OrdinaryRead mapping t a width (.Load .Data)
  aligned : a.toNat % width = 0
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run t =
    .ok (.Virtaddr a) t

theorem FetchContext.ld (ready : FetchContext m s base i) (r d : G) (off : BitVec 12)
    {v a : Address} {data : LinuxMapping}
    (known : r.get s = some v) (sum : v + off.signExtend 64 = a)
    (shape : (siteAt i).scalar = .LOAD (off,r.idx,d.idx,false,8))
    (grant : Readable data (prepare base i s) a 8) :
    fetchedStep base i s (regStep base i d (mappedBytes data a 8) s) := by
  obtain ⟨status, ms, mp⟩ := grant.mode.mstatus
  obtain ⟨mode, tr⟩ := grant.mode.translation
  have rd := field_vmem_from_RAM r.idx status mode ms mp grant.mode.user tr grant.ram grant.aligned
    (r.prepared known base i) sum grant.unmasked
  apply ready.writeG
  rw [shape]
  exact QEvent.RISCV64.execute_load _ off _ _ _ _ (d.write _ _) rd

theorem FetchContext.lwu (ready : FetchContext m s base 22)
    {v a : Address} {data : LinuxMapping}
    (known : G.x19.get s = some v) (sum : v + 4 = a)
    (grant : Readable data (prepare base 22 s) a 4) :
    fetchedStep base 22 s (regStep base 22 .x5 ((mappedBytes data a 4).setWidth 64) s) := by
  obtain ⟨status, ms, mp⟩ := grant.mode.mstatus
  obtain ⟨mode, tr⟩ := grant.mode.translation
  have rd := phase_vmem_from_RAM G.x19.idx status mode ms mp grant.mode.user tr grant.ram
    grant.aligned (G.x19.prepared known base 22) sum grant.unmasked
  apply ready.writeG
  exact ShellAddress.RISCV64.executeUnsignedLoad _ _ 4 G.x19.idx G.x5.idx 4
    (Or.inr (Or.inl rfl)) _ rd (G.x5.write _ _)

#print axioms FetchContext.ld
#print axioms FetchContext.lwu

end Libp2p.PeerFind.RISCV64
