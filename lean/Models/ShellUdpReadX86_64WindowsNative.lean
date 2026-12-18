import Models.ShellUdpReadX86_64WindowsTrace
import Requirements.ShellAddressX86_64Equal
namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure Native (r : Rights) (_b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 6
  resume : ret u = back
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32


structure Ready (r : Rights) (b : Word) (s : Cpu) (q p : Request) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  room : 2112 ≤ p.room
  writable : r.write (events s + word p.cursor + 64) 2048
  capacity : u.mem.readSize .q (desc s+128) = 128
  scratch : ∀ i, i+8 ≤ 136 → r.write (desc s+word i) 8
  socket : u.regs.rcx = q.socket
  address : u.regs.rdx = events s + word p.cursor + 64
  bytes : u.regs.r8 = 2048
  flags : u.regs.r9 = 0
  source : u.mem.readSize .q (u.regs.rsp+40) = desc s
  length : u.mem.readSize .q (u.regs.rsp+48) = desc s+128
  arg5 : r.read (u.regs.rsp+40) 8
  arg6 : r.read (u.regs.rsp+48) 8

def sourceValue (s : Cpu) (m : Mem) : ShellAddress.NativeValue :=
  let d := desc s
  ⟨(m.readSize .d (d+128)).setWidth 32,(m.readSize .w d).setWidth 16,
    (m.readSize .w (d+2)).setWidth 16,(m.readSize .d (d+4)).setWidth 32,
    m.readSize .q (d+8),m.readSize .q (d+16)⟩

def buffer (s : Cpu) (p : Request) := events s + word p.cursor + 64

def Copied (s : Cpu) (p : Request) (d : Reply) (n : Mem) :=
  ∀ j : Fin d.bytes.length, n.read (buffer s p + word j.val) = d.bytes[j]

def privateArea (s : Cpu) (x : Word) :=
  Region (desc s) 132 x ∨ Region (frame s) 32 x

def result (x : Word) := Value.sext .d (x &&& 4294967295#64)

structure Returned (s : Cpu) (p : Request) (d : Reply) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  count : match d.sender with
    | none => 2048 < (result (v.regs.rax)).toNat
    | some source => result (v.regs.rax) = word d.bytes.length ∧
        sourceValue s v.mem = source ∧ source.extent.toNat ≤ 128
  copied : Copied s p d v.mem
  changes : ∀ x, ¬privateArea s x → ¬Region (buffer s p) d.bytes.length x →
    v.mem.read x = u.mem.read x

end Libp2p.ShellUdpRead.X86_64.Windows
