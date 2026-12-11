import Proofs.CopyRISCV64Locality

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

def applyPeer (s : Machine) (peer : Peer) : Machine := patchByte s peer.1 peer.2

def LocalAt (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (i : Index) (s t : Machine) : Prop :=
  Fetched base i s t ∧ ∀ peer : Peer, PeerSafe p base inputs output peer.1 →
    Fetched base i (applyPeer s peer) (applyPeer t peer)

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
  intro peer safe
  have shifted := run (context.peer peer safe) (show (applyPeer t peer).regs.get? .PC = _ from pc)
    (show ptr.get (applyPeer t peer) = _ from reg)
  have stableRead := safe.mappedRead (s := t) readable
  rw [stableRead] at shifted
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
  intro peer safe
  have shifted := run (context.peer peer safe) (show (applyPeer t peer).regs.get? .PC = _ from pc)
    (show GPR.dest.get (applyPeer t peer) = _ from address)
    (show GPR.value.get (applyPeer t peer) = _ from value)
  have commute := safe.wordWrite (t := staged base 29 t) boundary word span
  change Fetched base 29 (applyPeer t peer)
    (put (patchWord (patchByte (staged base 29 t) peer.1 peer.2) (p.physical dst) word) .PC
      (sequentialTarget base 29)) at shifted
  rw [commute] at shifted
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
  intro peer safe
  have shifted := run (context.peer peer safe) (show (applyPeer t peer).regs.get? .PC = _ from pc)
    (show GPR.dest.get (applyPeer t peer) = _ from address)
    (show GPR.value.get (applyPeer t peer) = _ from value)
  have commute := safe.byteWrite (t := staged base 36 t) (word.truncate 8) inside
  change Fetched base 36 (applyPeer t peer)
    (put (patchByte (patchByte (staged base 36 t) peer.1 peer.2) (p.physical dst) (word.truncate 8)) .PC
      (sequentialTarget base 36)) at shifted
  rw [commute] at shifted
  exact shifted

end Libp2p.Copy.RISCV64
