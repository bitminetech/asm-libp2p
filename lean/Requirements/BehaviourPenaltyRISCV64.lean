import Models.BehaviourPenaltyRISCV64Scalar
import Models.VarintLengthRISCV64
import Models.RISCV64Placement
import Reference.BehaviourPenalty

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def physicalReg (index : Nat) : {r : Register // RegisterType r = Word} :=
  match index with
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

def projectReg (s : Machine) : regidx → Option Word
  | .Regidx index =>
    if index = 0#5 then some 0 else
      let ref := physicalReg index.toNat
      (s.regs.get? ref.1).map (cast ref.2)

structure Call where
  base : Address
  back : Address
  counter : Address
  count : Address

def Call.buffers (c : Call) : List Address := [c.counter, c.count]

def addressAt (a : Address) (offset : Nat) : Address := a + BitVec.ofNat 64 offset

def buffersSeparate (p : Placement) (a b : Address) (n m : Nat) : Prop :=
  ∀ i < n, ∀ j < m, p.physical (addressAt a i) ≠ p.physical (addressAt b j)

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15
  | .x16 | .x17 | .x28 | .x29 | .x30 | .x31 | .fcsr | .mstatus => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

-- The flag instruction may update these CSRs, but cannot erase them or select
-- an arbitrary privilege/translation mode between memory accesses.
inductive Control : Option (BitVec 32) → Option (BitVec 64) →
    Option (BitVec 32) → Option (BitVec 64) → Prop where
  | same (f m) : Control f m f m
  | flags {f m ctl status} (prior : Control f m (some ctl) (some status)) (bits : BitVec 5) :
      Control f m (some (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange ctl 7 5 (_get_Fcsr_FRM ctl)) 4 0 bits))
        (some (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1))

structure Stable (p : Placement) (s t : Machine) : Prop where
  kept : Kept s t
  ram : RAMFrame p.ordinary s t
  control : Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)

structure Profile (s : Machine) : Prop where
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLandingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  csr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s
  user : s.regs.get? .cur_privilege = some .User
  control : ∃ fcsr, s.regs.get? .fcsr = some fcsr
  data : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ (translationMode .User).run s = .ok mode s
  float : ∃ isa status, s.regs.get? .misa = some isa ∧ s.regs.get? .mstatus = some status ∧
    _get_Misa_F isa = 1#1 ∧ _get_Mstatus_FS status ≠ 0#2
  noZfinx : (currentlyEnabled .Ext_Zfinx).run s = .ok false s

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  codeAligned : c.base.toNat % 2 = 0
  codeMapped : ImageMapped (p.view s) c.base
  argValid : ∀ a ∈ c.buffers, (⟨a, 8⟩ : Region).Valid
  argAligned : ∀ a ∈ c.buffers, a.toNat % 8 = 0
  pc : s.regs.get? .PC = some c.base
  link : s.regs.get? .x1 = some c.back
  stack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  counterArg : s.regs.get? .x10 = some c.counter
  countArg : s.regs.get? .x11 = some c.count
  backAligned : Sail.BitVec.access c.back 0 = 0#1
  backOutside : ∀ site ∈ scalarSites, addressAt c.base site.offset ≠ c.back
  gprs : ∀ r : regidx, ∃ w, projectReg s r = some w
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n →
      ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a ∈ c.buffers,
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a ∈ c.buffers,
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  write : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.counter (p.physical c.counter)
  writableContiguous : ∀ i < 8, p.physical (addressAt c.counter i) = addressAt (p.physical c.counter) i
  writableOrdinary : ∀ i < 8, p.ordinary (addressAt (p.physical c.counter) i)
  separateCode : buffersSeparate p c.base c.counter executableExtent 8
  separateCount : buffersSeparate p c.count c.counter 8 8
  separateReturn : buffersSeparate p c.back c.counter 2 8

def reference (c : Call) (p : Placement) (s : Machine) : Word × Exceptions :=
  update .riscv64 (mappedBytes (p.view s) c.counter 8) (mappedBytes (p.view s) c.count 8)

end Libp2p.BehaviourPenalty.RISCV64
