import Models.YamuxHeaderX86_64Trace
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.YamuxHeader.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq Preserved ambient applyStateWrites)

/-- The pinned ISA provides total byte memory. The caller and loader supply
    access rights and stable mapped regions according to the target OS. -/
structure Permissions where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def inputAddresses (s : Cpu) : List Val :=
  [s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx]

structure Entry (permissions : Permissions) (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2^64
  codeExecutable : ∀ i, i < image.length → permissions.executable (base + BitVec.ofNat 64 i)
  codeCanonical : ∀ i, i < image.length → canonical (base + BitVec.ofNat 64 i) = true
  inputValid : ∀ address ∈ inputAddresses s, address.toNat + 8 ≤ 2^64
  inputAligned : ∀ address ∈ inputAddresses s, address.toNat % 8 = 0
  inputReadable : ∀ address ∈ inputAddresses s, ∀ i : Fin 8,
    permissions.readable (address + BitVec.ofNat 64 i.val) ∧
    canonical (address + BitVec.ofNat 64 i.val) = true
  outputExtent : s.regs.r8.toNat + 12 ≤ 2^64
  outputAligned : s.regs.r8.toNat % 8 = 0
  outputWritable : ∀ i : Fin 12, permissions.writable (s.regs.r8 + BitVec.ofNat 64 i.val) ∧
    canonical (s.regs.r8 + BitVec.ofNat 64 i.val) = true
  stackExtent : s.regs.rsp.toNat + 8 < 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackReadable : ∀ i : Fin 8, permissions.readable (s.regs.rsp + BitVec.ofNat 64 i.val) ∧
    canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j
  codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
    s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j
  inputApart : ∀ address ∈ inputAddresses s, ∀ (i : Fin 8) (j : Fin 12),
    address + BitVec.ofNat 64 i.val ≠ s.regs.r8 + BitVec.ofNat 64 j.val
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnExecutable : permissions.executable (s.mem.readSize .q s.regs.rsp)
  returnOutside : (s.mem.readSize .q s.regs.rsp - base).toNat ∉ offsets

def dataTrace (s : Cpu) : List (List (Bool × Val × Nat)) :=
  (List.range 14).map (expectedDataAccess s)

def Run (base : Val) (s final : Cpu) : Prop :=
  LiveRetires base 14 s final ∧ IndexedRun base s (dataTrace s) final

def ReferenceClaim : Prop := ∀ permissions base s, Entry permissions base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0 ∧ final.mem = referenceMemory s

def ABIClaim : Prop := ∀ permissions base s, Entry permissions base s → ∃ final, Run base s final ∧
  Preserved final.regs s.regs ∧ final.regs.rsp = s.regs.rsp + 8 ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none

def MemoryClaim : Prop := ∀ permissions base s, Entry permissions base s →
  ∃ final, Run base s final ∧
    (∀ a, (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) → final.mem.read a = s.mem.read a) ∧
    (∀ events ∈ dataTrace s, ∀ p n, (false, p, n) ∈ events →
      n = 8 ∧ (p ∈ inputAddresses s ∨ p = s.regs.rsp)) ∧
    (∀ events ∈ dataTrace s, ∀ p n, (true, p, n) ∈ events →
      ∃ offset : Nat, p = s.regs.r8 + BitVec.ofNat 64 offset ∧ offset + n ≤ 12)

def TerminationClaim : Prop := ∀ permissions base s, Entry permissions base s → ∃ final, Run base s final ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ (∀ other, LiveRetires base 14 s other → other = final) ∧
  ∀ k, k < 14 → ∀ middle, LiveRetires base k s middle → middle.rip ≠ final.rip

def ConcurrencyClaim : Prop := ∀ permissions base s, Entry permissions base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = 15 →
    (∀ w ∈ slots.flatten, permissions.writable w.1) →
    (∀ w ∈ slots.flatten, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ e ∈ dataTrace s, ∀ addr count, (false, addr, count) ∈ e →
      ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ e ∈ dataTrace s, ∀ addr count, (true, addr, count) ∈ e →
      ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i) →
    ∃ final, Interleaves base s (dataTrace s) final ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧ Preserved final.regs s.regs ∧
      ReadEq final.mem (applyStateWrites {s with mem := referenceMemory s} slots.flatten).mem

/-- Code, buffer/stack addresses and the return address are public. The
    caller controls preparation, call timing and use of the output. -/
def PublicTraceClaim : Prop := ∀ permission base s t, Entry permission base s → Entry permission base t →
  inputAddresses s = inputAddresses t → s.regs.r8 = t.regs.r8 → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ dataTrace s = dataTrace t ∧
    ∀ k, k < 14 → ∀ sm tm, LiveRetires base k s sm → LiveRetires base k t tm → sm.rip = tm.rip

def DisclosureClaim : Prop := ∀ permissions base s, Entry permissions base s → ∃ final, Run base s final ∧
  final.regs.rax = 0 ∧ final.mem = referenceMemory s ∧ ambient final = ambient s

def TimingClaim : Prop :=
  instructions.length = 14 ∧ instructions.all timingAllowed = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ permissions base s, Entry permissions base s →
  ∃ final, Run base s final ∧ ambient final = ambient s ∧ final.ms = none

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.YamuxHeader.X86_64
