import Proofs.OnUnsubscribeRISCV64Begin
import Models.OnUnsubscribeRISCV64Walk
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Looking (c : Call) (p : Mapping) (s t : Machine) (pc : Word) : Prop extends
    At c p s t pc where
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  untouched : Untouched c.a (view p s) (view p t)

structure Starting (c : Call) (p : Mapping) (s t : Machine) : Prop extends
    Looking c p s t (c.base+16) where
  eventPtr : t.regs.get? .x10 = some (c.a.input)
  statePtr : t.regs.get? .x11 = some (c.a.state)

structure Tracking (c : Call) (p : Mapping) (s t : Machine) (i : Nat) (pc : Word) : Prop extends
    Looking c p s t pc where
  cell : t.regs.get? .x10 = some (word i)
  topic : t.regs.get? .x11 = some (c.a.topic i)
  size : t.regs.get? .x14 = some (word c.a.q.name.length)
  src : t.regs.get? .x15 = some (c.a.source)
  count : t.regs.get? .x16 = some (word (c.a.q.count - i))

structure Comparing (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends
    Tracking c p s t i (c.base+68) where
  text : t.regs.get? .x12 = some (c.a.topic i+32)
  index : t.regs.get? .x13 = some (word j)

def selectedPC (c : Call) : Option Nat → Word
  | none => c.base+428
  | some _ => c.base+116

structure LocatedRow (c : Call) (p : Mapping) (s t : Machine) (o : Option Nat) : Prop extends
    Looking c p s t (selectedPC c o) where
  placed : ∀ i, o = some i → t.regs.get? .x10 = some (word i) ∧ t.regs.get? .x11 = some (c.a.topic i)

variable {i j : Nat}
open IdxFind.RISCV64 (reg17 put17 reg5 put5)
theorem Live.loadByte5 {i j : Fin 111} (l : Live c p s t i) (e : Boundary c p s)
    {a ptr : Word} {x : BitVec 8} (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 5,.Regidx 5,true,1))
    (ok : c.access a 1) (effective : ptr + sign_extend (m := 64) imm = a)
    (known : t.regs.get? .x5 = some ptr) (value : (p.view t).byteAt a = x)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t .x5 (x.setWidth 64)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e _ _ rfl (by decide) seq
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.dataProfile _ prep
  have mapped := byte_vmem_from_RAM status mode ms mprv user trans (e.read m prep a 1 ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address (reg5 m _ ((prepare_read (by decide)).trans known))
    effective (e.readUnmasked _ prep a 1 ok) mapped
  rw [shape,← value]
  exact IdLess.RISCV64.execute_load_byte m imm (.Regidx 5) (.Regidx 5) _ _ (put5 m _) access

theorem Live.loadByte17 {i j : Fin 111} (l : Live c p s t i) (e : Boundary c p s)
    {a ptr : Word} {x : BitVec 8} (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 17,.Regidx 17,true,1))
    (ok : c.access a 1) (effective : ptr + sign_extend (m := 64) imm = a)
    (known : t.regs.get? .x17 = some ptr) (value : (p.view t).byteAt a = x)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t .x17 (x.setWidth 64)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e _ _ rfl (by decide) seq
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.dataProfile _ prep
  have mapped := byte_vmem_from_RAM status mode ms mprv user trans (e.read m prep a 1 ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address (reg17 m _ ((prepare_read (by decide)).trans known))
    effective (e.readUnmasked _ prep a 1 ok) mapped
  rw [shape,← value]
  exact IdLess.RISCV64.execute_load_byte m imm (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access



end Libp2p.OnUnsubscribe.RISCV64
