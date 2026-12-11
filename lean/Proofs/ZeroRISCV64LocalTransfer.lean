import Proofs.ZeroRISCV64Locality

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (GPR applyPeers applyPeers_regs)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

def LocalAt (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (i : Index) (s t : Machine) : Prop :=
  Fetched base i s t ∧ ∀ peers : List Peer, SafeBatch p base inputs output peers →
    Fetched base i (applyPeers s peers) (applyPeers t peers)

theorem Context.localLoad {p : Placement} {base address ptrValue : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {dst : GPR} {offset : BitVec 12} (which : LoadSite i offset (.Regidx dst.index))
    (reg : GPR.descriptor.get t = some ptrValue) (sum : ptrValue + sign_extend (m := 64) offset = address)
    (readable : ∃ r ∈ inputs, Span r address 8) (aligned : address.toNat % 8 = 0) :
    LocalAt p base inputs output i t
      (linearState base i dst (extend_value false (mappedBytes (p.view t) address 8)) t) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base i))
      (value : GPR.descriptor.get before = some ptrValue) :
      Fetched base i before (linearState base i dst
        (extend_value false (mappedBytes (p.view before) address 8)) before) := by
    have ready := current.read boundary (i := i) (Or.inr rfl) readable (fun _ => aligned)
    refine loadFetched (current.codeAt boundary atPC) which (readStaged .descriptor value) sum
      ready.unmasked ready.grant ready.profile aligned (dst.write _ _) ?_
    rw [dst.setNextPC]
    exact read_put _ _ _
  refine ⟨run context pc reg, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs]) (by rwa [GPR.getPeers])
  rw [safe.mappedRead (s := t) readable, linearState_peers] at shifted
  exact shifted

theorem Context.localWordStore {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base 11))
    (address : GPR.source.get t = some dst)
    (span : Span output dst 8) (aligned : dst.toNat % 8 = 0) :
    LocalAt p base inputs output 11 t
      (put (patchWord (staged base 11 t) (p.physical dst) 0) .PC (sequentialTarget base 11)) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base 11))
      (addr : GPR.source.get before = some dst) :=
    wordStoreFetched (current.codeAt boundary atPC) (readStaged .source addr)
      (boundary.write _ (current.stable.put .nextPC _ rfl) dst span aligned) aligned
  refine ⟨run context pc address, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [GPR.getPeers])
  have commute := safe.wordWrite (t := staged base 11 t) boundary 0 span
  have stage : staged base 11 (applyPeers t peers) = applyPeers (staged base 11 t) peers :=
    put_peers _ _ _ _
  rw [stage, commute, put_peers] at shifted
  exact shifted

theorem Context.localByteStore {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base 16))
    (address : GPR.source.get t = some dst)
    (inside : output.Contains dst) :
    LocalAt p base inputs output 16 t
      (put (patchByte (staged base 16 t) (p.physical dst) 0) .PC (sequentialTarget base 16)) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base 16))
      (addr : GPR.source.get before = some dst) :=
    byteStoreFetched (current.codeAt boundary atPC) (readStaged .source addr)
      (boundary.writeByte _ (current.stable.put .nextPC _ rfl) dst inside)
  refine ⟨run context pc address, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [GPR.getPeers])
  have commute := safe.byteWrite (t := staged base 16 t) 0 inside
  have stage : staged base 16 (applyPeers t peers) = applyPeers (staged base 16 t) peers :=
    put_peers _ _ _ _
  rw [stage, commute, put_peers] at shifted
  exact shifted

end Libp2p.Zero.RISCV64
