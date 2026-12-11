import Proofs.CopyRISCV64Locality

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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
    {ptr dst : GPR} {offset : BitVec 12} {unsigned : Bool} {width : Nat}
    (which : LoadSite i offset (.Regidx ptr.index) (.Regidx dst.index) unsigned width)
    (reg : ptr.get t = some ptrValue) (sum : ptrValue + sign_extend (m := 64) offset = address)
    (readable : ∃ r ∈ inputs, Span r address width) (aligned : width = 8 → address.toNat % 8 = 0) :
    LocalAt p base inputs output i t
      (linearState base i dst (extend_value unsigned (mappedBytes (p.view t) address width)) t) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base i)) (value : ptr.get before = some ptrValue) :
      Fetched base i before (linearState base i dst
        (extend_value unsigned (mappedBytes (p.view before) address width)) before) := by
    have ready := current.read boundary (i := i) which.widthCases readable aligned
    exact loadFetched (current.codeAt boundary atPC) which value sum ready.unmasked ready.grant ready.profile aligned
  refine ⟨run context pc reg, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [GPR.getPeers])
  have stableRead := safe.mappedRead (s := t) readable
  rw [stableRead] at shifted
  rw [linearState_peers] at shifted
  exact shifted

theorem Context.localWordStore {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base 29))
    {word : Word} (address : GPR.dest.get t = some dst) (value : GPR.value.get t = some word)
    (span : Span output dst 8) (aligned : dst.toNat % 8 = 0) :
    LocalAt p base inputs output 29 t
      (put (patchWord (staged base 29 t) (p.physical dst) word) .PC (sequentialTarget base 29)) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base 29))
      (addr : GPR.dest.get before = some dst) (input : GPR.value.get before = some word) :=
    wordStoreFetched (current.codeAt boundary atPC) addr input
      (boundary.write _ (current.stable.put .nextPC _ rfl) dst span aligned) aligned
  refine ⟨run context pc address value, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [GPR.getPeers])
    (by rwa [GPR.getPeers])
  have commute := safe.wordWrite (t := staged base 29 t) boundary word span
  have stage : staged base 29 (applyPeers t peers) = applyPeers (staged base 29 t) peers :=
    put_peers _ _ _ _
  rw [stage, commute, put_peers] at shifted
  exact shifted

theorem Context.localByteStore {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base 36))
    {word : Word} (address : GPR.dest.get t = some dst) (value : GPR.value.get t = some word)
    (inside : output.Contains dst) :
    LocalAt p base inputs output 36 t
      (put (patchByte (staged base 36 t) (p.physical dst) (word.truncate 8)) .PC (sequentialTarget base 36)) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base 36))
      (addr : GPR.dest.get before = some dst) (input : GPR.value.get before = some word) :=
    byteStoreFetched (current.codeAt boundary atPC) addr input
      (boundary.writeByte _ (current.stable.put .nextPC _ rfl) dst inside)
  refine ⟨run context pc address value, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [GPR.getPeers])
    (by rwa [GPR.getPeers])
  have commute := safe.byteWrite (t := staged base 36 t) (word.truncate 8) inside
  have stage : staged base 36 (applyPeers t peers) = applyPeers (staged base 36 t) peers :=
    put_peers _ _ _ _
  rw [stage, commute, put_peers] at shifted
  exact shifted

end Libp2p.Copy.RISCV64
