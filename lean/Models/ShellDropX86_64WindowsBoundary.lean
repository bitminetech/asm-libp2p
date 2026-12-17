import Models.ShellDropX86_64WindowsContract
namespace Libp2p.ShellDrop.X86_64.Windows
open ShellConnEvent
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def entry (s : Cpu) := s.regs.rdi
def events (s : Cpu) := s.regs.rsi
def errorPtr (s : Cpu) := s.regs.rdx
def api (b : Word) := b+237264
def resume (b : Word) := b+96
def frame (s : Cpu) := s.regs.rsp-40
def link (s : Cpu) := frame s-8
def body (s : Cpu) (p : Word) := Region (link s) 48 p

inductive Field (s : Cpu) (l : Lease) (q : Request) : Word → Word → Prop
  | extent : Field s l q (events s) (word q.extent)
  | offset : Field s l q (events s+8) (word q.offset)
  | count : Field s l q (events s+16) (word q.count)
  | handle : Field s l q (entry s+8) q.handle
  | error : Field s l q (errorPtr s) q.value
  | socket : Field s l q (entry s) l.socket

inductive Output (s : Cpu) (q : Request) : Word → Prop
  | w0 : Output s q (events s+16)
  | w1 : Output s q (dest (events s) q)
  | w2 : Output s q (dest (events s) q+8)
  | w3 : Output s q (dest (events s) q+16)
  | w4 : Output s q (dest (events s) q+24)
  | w5 : Output s q (entry s)
  | w6 : Output s q (entry s+16)
  | w7 : Output s q (entry s+24)

def changed (s : Cpu) (q : Request) (p : Word) := Fits q ∧ ∃ a, Output s q a ∧ Region a 8 p
def owned (s : Cpu) (q : Request) (p : Word) := body s p ∨ changed s q p

structure Boundary (r : Rights) (b : Word) (s : Cpu) (l : Lease) (q : Request) : Prop where
  valid : Valid q
  closed : q.kind = 6
  sole : Eligible l
  entryBounds : (entry s).toNat % 8 = 0 ∧ (entry s).toNat + 32 ≤ 2^64
  listBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  errorBounds : (errorPtr s).toNat % 8 = 0 ∧ (errorPtr s).toNat + 8 ≤ 2^64
  independent : ∀ p, Region (entry s) 32 p → ¬Region (events s) q.extent p
  inputFree : ∀ p, owned s q p → ¬Region (errorPtr s) 8 p
  stackFree : ∀ p, body s p → ¬changed s q p
  distinct : ∀ a v, Field s l q a v → ∀ p, Region a 8 p → ¬body s p
  fields : ∀ a v, Field s l q a v → s.mem.readSize .q a = v
  read : ∀ a v, Field s l q a v → r.read a 8
  write : Fits q → ∀ a, Output s q a → r.write a 8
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
  apiCode : r.execute (api b) 6
  apiTarget : canonical (api b) = true
  apiExtent : (api b).toNat + 6 ≤ 2^64
  separate : ∀ p, owned s q p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    ¬Region (api b) 6 p
  stackExtent : 48 ≤ s.regs.rsp.toNat
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  shadow : r.write (frame s) 32 ∧ r.read (frame s) 32

end Libp2p.ShellDrop.X86_64.Windows
