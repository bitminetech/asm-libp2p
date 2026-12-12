import Models.McSentRISCV64Contract
import Models.RISCV64Placement

namespace Libp2p.McSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x7 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Profile (s : Machine) : Prop :=
  (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

inductive Readable (data : CallData) : Address → Prop where
  | peer : Readable data data.query
  | config : Readable data (data.query + 8)
  | current : Readable data data.slot

def PhysicalApart (p : Placement) (a : Address) (n : Nat) (b : Address) (m : Nat) : Prop :=
  ∀ i < n, ∀ j < m, p.physical (a + BitVec.ofNat 64 i) ≠ p.physical (b + BitVec.ofNat 64 j)

structure Boundary (base stop : Address) (data : CallData) (bytes peers : Nat)
    (p : Placement) (s : Machine) : Prop where
  geometry : Geometry data.entry data.query data.output data.peer bytes peers
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (p.view s) base
  initialEntry : s.regs.get? .x10 = some data.entry
  initialQuery : s.regs.get? .x11 = some data.query
  initialOutput : s.regs.get? .x12 = some data.output
  initialPC : s.regs.get? .PC = some base
  initialReturn : s.regs.get? .x1 = some stop
  stackAligned : ∃ stack, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  peerWord : mappedBytes (p.view s) data.query 8 = data.peer
  configWord : mappedBytes (p.view s) (data.query + 8) 8 = data.config
  counterWord : mappedBytes (p.view s) data.slot 8 = data.word
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, Readable data a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, Readable data a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, a = data.slot ∨ a = data.output →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, a = data.slot ∨ a = data.output → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, a = data.slot ∨ a = data.output → ∀ i < 8,
    p.ordinary (p.physical a + BitVec.ofNat 64 i)
  stateInjective : ∀ i < bytes, ∀ j < bytes,
    p.physical (data.entry + BitVec.ofNat 64 i) = p.physical (data.entry + BitVec.ofNat 64 j) → i = j
  stateCode : PhysicalApart p base executableExtent data.slot 8
  outCode : PhysicalApart p base executableExtent data.output 8
  stateQuery : PhysicalApart p data.query 16 data.slot 8
  outQuery : PhysicalApart p data.query 16 data.output 8
  stateOut : PhysicalApart p data.entry bytes data.output 8
  stateReturn : PhysicalApart p stop 2 data.slot 8
  outputReturn : PhysicalApart p stop 2 data.output 8

structure Call where
  base : Address
  stop : Address
  data : CallData
  bytes : Nat
  peers : Nat

abbrev CallBoundary (c : Call) (p : Placement) (s : Machine) :=
  Boundary c.base c.stop c.data c.bytes c.peers p s

end Libp2p.McSent.RISCV64
