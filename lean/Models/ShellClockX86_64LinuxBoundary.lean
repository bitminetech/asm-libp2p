import Models.ShellClockX86_64LinuxContract
namespace Libp2p.ShellClock.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def entry (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp
def body (s : Cpu) (p : Word) := Region (frame s) 0 p

def owned (s : Cpu) (p : Word) := body s p ∨ Region (entry s) 56 p
def origin (b : Word) (j : Nat) := b + word ([17, 79, 110] : List Nat)[j]!
def resume (b : Word) (j : Nat) := b + word ([19, 81, 112] : List Nat)[j]!

structure Boundary (r : Rights) (b : Word) (s : Cpu) : Prop where
  bounds : (entry s).toNat % 8 = 0 ∧ (entry s).toNat + 56 ≤ 2^64
  stackFree : ∀ p, body s p → ¬Region (entry s) 56 p
  read : ∀ j, j+8 ≤ 56 → r.read (entry s+word j) 8
  write : ∀ j, j+8 ≤ 56 → r.write (entry s+word j) 8
  writable : ∀ j n, j+n ≤ 56 → r.write (entry s+word j) n
  codeImage : ImageLoaded b s.mem
  start : s.rip = b
  running : s.ms = none
  code : CodeRights r b
  targets : ∀ j ∈ offsets, canonical (b+word j) = true
  codeExtent : b.toNat + image.length ≤ 2^64
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ j < image.length, b + word j ≠ ret s
  retR : r.read s.regs.rsp 8
  retX : r.execute (ret s) 1
  apiCode : ∀ j, j < 3 → r.execute (origin b j) 2
  apiTarget : ∀ j, j < 3 → canonical (origin b j) = true
  apiExtent : ∀ j, j < 3 → (origin b j).toNat + 2 ≤ 2^64
  separate : ∀ p, owned s p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    (∀ j, j < 3 → ¬Region (origin b j) 2 p)

end Libp2p.ShellClock.X86_64.Linux
