import Proofs.CopyRISCV64LoopTail

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchWord patchByte)

structure PayloadRead (mapping : LinuxMapping) (s : Machine) (src : Address) (width : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr src) (.Load .Data)).run s = .ok (.Virtaddr src) s
  grant : OrdinaryRead mapping s src width (.Load .Data)
  profile : UserRAM s
  aligned : width = 8 → src.toNat % 8 = 0

def wordLoaded (mapping : LinuxMapping) (base src : Address) (s : Machine) : Machine :=
  linearState base 28 .value (extend_value false (mappedBytes mapping src 8)) s

def byteLoaded (mapping : LinuxMapping) (base src : Address) (s : Machine) : Machine :=
  linearState base 35 .value (extend_value true (mappedBytes mapping src 1)) s

theorem wordTransfer {mapping : LinuxMapping} {base src dst physical : Address} {s : Machine}
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst)
    (load : CodeAt mapping base 28 s) (read : PayloadRead mapping (staged base 28 s) src 8)
    (store : CodeAt mapping base 29 (wordLoaded mapping base src s))
    (write : OrdinaryWordWrite (staged base 29 (wordLoaded mapping base src s)) dst physical)
    (aligned : dst.toNat % 8 = 0) :
    ∃ t, t = put (patchWord (staged base 29 (wordLoaded mapping base src s)) physical
        (extend_value false (mappedBytes mapping src 8))) .PC (sequentialTarget base 29) ∧
      Run base [28, 29] s t ∧
      t.regs.get? .PC = some (sitePC base 30) ∧
      t.mem = (patchWord s physical (extend_value false (mappedBytes mapping src 8))).mem ∧
      (∀ q : GPR, q ≠ .value → q.get t = q.get s) := by
  let middle := wordLoaded mapping base src s
  have fetchLoad : Fetched base 28 s middle := by
    apply loadFetched load (ptr := .source) (dst := .value) LoadSite.word source _ read.unmasked
      read.grant read.profile read.aligned
    change src + 0#64 = src
    exact BitVec.add_zero _
  have readDst : GPR.dest.get middle = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.value)).trans destination
  have fetchStore := wordStoreFetched store readDst linearState_get write aligned
  refine ⟨_, rfl, .step fetchLoad (.single fetchStore), ?_, rfl, ?_⟩
  · rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  · intro q apart
    rw [GPR.getPC]
    change q.get (put middle .nextPC _) = _
    rw [GPR.getNext]
    exact linearState_getOther apart

theorem byteTransfer {mapping : LinuxMapping} {base src dst physical : Address} {s : Machine}
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst)
    (load : CodeAt mapping base 35 s) (read : PayloadRead mapping (staged base 35 s) src 1)
    (store : CodeAt mapping base 36 (byteLoaded mapping base src s))
    (write : OrdinaryByteWrite (staged base 36 (byteLoaded mapping base src s)) dst physical) :
    ∃ t, t = put (patchByte (staged base 36 (byteLoaded mapping base src s)) physical
        ((extend_value true (mappedBytes mapping src 1)).truncate 8)) .PC (sequentialTarget base 36) ∧
      Run base [35, 36] s t ∧
      t.regs.get? .PC = some (sitePC base 37) ∧
      t.mem = (patchByte s physical ((extend_value true (mappedBytes mapping src 1)).truncate 8)).mem ∧
      (∀ q : GPR, q ≠ .value → q.get t = q.get s) := by
  let middle := byteLoaded mapping base src s
  have fetchLoad : Fetched base 35 s middle := by
    apply loadFetched load (ptr := .source) (dst := .value) LoadSite.byte source _ read.unmasked
      read.grant read.profile read.aligned
    change src + 0#64 = src
    exact BitVec.add_zero _
  have readDst : GPR.dest.get middle = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.value)).trans destination
  have fetchStore := byteStoreFetched store readDst linearState_get write
  refine ⟨_, rfl, .step fetchLoad (.single fetchStore), ?_, rfl, ?_⟩
  · rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  · intro q apart
    rw [GPR.getPC]
    change q.get (put middle .nextPC _) = _
    rw [GPR.getNext]
    exact linearState_getOther apart

theorem runIterations {base : Address} {body : List Index} {inv : Nat → Machine → Prop}
    {n : Nat} {s : Machine} (start : inv n s)
    (iteration : ∀ k u, inv (k + 1) u → ∃ v, Run base body u v ∧ inv k v) :
    ∃ t, Run base ((List.replicate n body).flatten) s t ∧ inv 0 t := by
  induction n generalizing s with
  | zero => exact ⟨s, .done s, start⟩
  | succ k ih =>
    obtain ⟨mid, one, ready⟩ := iteration k s start
    obtain ⟨t, rest, done⟩ := ih ready
    exact ⟨t, one.append rest, done⟩

end Libp2p.Copy.RISCV64
