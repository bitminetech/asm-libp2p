import Proofs.ByteEqualityRISCV64Locality

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (GPR Word applyPeers applyPeers_regs)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchWord)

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

theorem Context.localPayload {p : Placement} {base address : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output) (pc : t.regs.get? .PC = some (sitePC base i))
    {src dst : GPR} (which : PayloadLoadSite i (.Regidx src.index) (.Regidx dst.index))
    (reg : src.get t = some address) (readable : ∃ r ∈ inputs, Span r address 1) :
    LocalAt p base inputs output i t
      (linearState base i dst (extend_value true (mappedBytes (p.view t) address 1)) t) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base i)) (value : src.get before = some address) :
      Fetched base i before (linearState base i dst
        (extend_value true (mappedBytes (p.view before) address 1)) before) := by
    have ready := current.read boundary (i := i) (Or.inl rfl) readable (fun impossible => by omega)
    refine payloadLoadFetched (current.codeAt boundary atPC) which (readStaged src value)
      ready.unmasked ready.grant ready.profile (dst.write _ _) ?_
    rw [dst.setNextPC]
    exact read_put _ _ _
  refine ⟨run context pc reg, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs]) (by rwa [GPR.getPeers])
  rw [safe.mappedRead (s := t) readable, linearState_peers] at shifted
  exact shifted

theorem readOutput {s : Machine} {value : Word} (known : s.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 value known]

theorem Context.localWordStore {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base 26))
    (address : t.regs.get? .x13 = some dst) {word : Word}
    (value : GPR.mode.get t = some word)
    (span : Span output dst 8) (aligned : dst.toNat % 8 = 0) :
    LocalAt p base inputs output 26 t
      (put (patchWord (staged base 26 t) (p.physical dst) word) .PC (sequentialTarget base 26)) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base 26))
      (addr : before.regs.get? .x13 = some dst) (val : GPR.mode.get before = some word) :=
    have stagedAddr : (staged base 26 before).regs.get? .x13 = some dst :=
      (read_put_other before .nextPC .x13 _ (by decide)).trans addr
    wordStoreFetched (current.codeAt boundary atPC) (readOutput stagedAddr) (readStaged .mode val)
      (boundary.write _ (current.stable.put .nextPC _ rfl) dst span aligned) aligned
  refine ⟨run context pc address value, ?_⟩
  intro peers safe
  have shifted := run (context.peers peers safe) (by rwa [applyPeers_regs])
    (by rwa [applyPeers_regs]) (by rwa [GPR.getPeers])
  have commute := safe.wordWrite (t := staged base 26 t) boundary word span
  have stage : staged base 26 (applyPeers t peers) = applyPeers (staged base 26 t) peers :=
    put_peers _ _ _ _
  rw [stage, commute, put_peers] at shifted
  exact shifted

end Libp2p.ByteEquality.RISCV64
