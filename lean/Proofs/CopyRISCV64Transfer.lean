import Proofs.CopyRISCV64Registers
import Proofs.CopyRISCV64RAM

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchWord patchByte)

theorem LoadSite.widthCases {i : Index} {offset : BitVec 12} {ptr dst : regidx}
    {unsigned : Bool} {width : Nat} (which : LoadSite i offset ptr dst unsigned width) :
    width = 1 ∨ width = 8 := by
  cases which <;> decide

theorem loadFetched {mapping : LinuxMapping} {base address ptrValue : Address}
    {s : Machine} {i : Index} (code : CodeAt mapping base i s)
    {ptr dst : GPR} {offset : BitVec 12} {unsigned : Bool} {width : Nat}
    (which : LoadSite i offset (.Regidx ptr.index) (.Regidx dst.index) unsigned width)
    (read : ptr.get s = some ptrValue)
    (sum : ptrValue + sign_extend (m := 64) offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (staged base i s) =
      .ok (.Virtaddr address) (staged base i s))
    (grant : OrdinaryRead mapping (staged base i s) address width (.Load .Data))
    (profile : UserRAM (staged base i s))
    (aligned : width = 8 → address.toNat % 8 = 0) :
    Fetched base i s (put (dst.set (staged base i s)
      (extend_value unsigned (mappedBytes mapping address width))) .PC (sequentialTarget base i)) := by
  exact code.linear dst _ (loadEffect which
    (readRAM (ptr.readStaged read) sum unmasked grant profile which.widthCases aligned) (dst.write _ _))

theorem wordStoreFetched {mapping : LinuxMapping} {base address physical : Address}
    {s : Machine} {word : Word} (code : CodeAt mapping base 29 s)
    (dest : GPR.dest.get s = some address) (value : GPR.value.get s = some word)
    (grant : OrdinaryWordWrite (staged base 29 s) address physical) (aligned : address.toNat % 8 = 0) :
    Fetched base 29 s (put (patchWord (staged base 29 s) physical word) .PC (sequentialTarget base 29)) := by
  apply fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher
  · exact storeWordEffect (GPR.value.readStaged value)
      (wordStoreRAM word grant aligned (GPR.dest.readStaged dest))
  · change (staged base 29 s).regs.get? .nextPC = _
    exact read_put _ _ _

theorem byteStoreFetched {mapping : LinuxMapping} {base address physical : Address}
    {s : Machine} {word : Word} (code : CodeAt mapping base 36 s)
    (dest : GPR.dest.get s = some address) (value : GPR.value.get s = some word)
    (grant : OrdinaryByteWrite (staged base 36 s) address physical) :
    Fetched base 36 s (put (patchByte (staged base 36 s) physical (word.truncate 8))
      .PC (sequentialTarget base 36)) := by
  apply fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher
  · exact storeByteEffect (GPR.value.readStaged value)
      (byteStoreRAM (word.truncate 8) grant (GPR.dest.readStaged dest))
  · change (staged base 36 s).regs.get? .nextPC = _
    exact read_put _ _ _

end Libp2p.Copy.RISCV64
