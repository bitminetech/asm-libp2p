import Models.ShellClockX86_64WindowsContract
namespace Libp2p.ShellClock.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def entry (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp-40
def link (s : Cpu) := frame s-8
def body (s : Cpu) (p : Word) := Region (link s) 48 p

def owned (s : Cpu) (p : Word) := body s p ∨ Region (entry s) 56 p
def origin (b : Word) (j : Nat) := b + word ([232592, 232608, 232576, 232176] : List Nat)[j]!
def resume (b : Word) (j : Nat) := b + word ([18, 40, 91, 150] : List Nat)[j]!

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
  apiCode : ∀ j, j < 4 → r.execute (origin b j) 6
  apiTarget : ∀ j, j < 4 → canonical (origin b j) = true
  apiExtent : ∀ j, j < 4 → (origin b j).toNat + 6 ≤ 2^64
  separate : ∀ p, owned s p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    (∀ j, j < 4 → ¬Region (origin b j) 6 p)
  stackExtent : 48 ≤ s.regs.rsp.toNat
  spillW : r.write (frame s+32) 8
  spillR : r.read (frame s+32) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  shadow : r.write (frame s) 32 ∧ r.read (frame s) 32

end Libp2p.ShellClock.X86_64.Windows
