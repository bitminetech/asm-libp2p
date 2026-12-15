import Models.DecayRISCV64Scalar
import Models.VarintLengthRISCV64
import Models.RISCV64Placement
import Reference.Decay

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Call where
  base : Address
  back : Address
  counter : Address
  factor : Address
  threshold : Address

def Call.buffers (c : Call) : List Address := [c.counter, c.factor, c.threshold]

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
  multiply : (currentlyEnabled .Ext_M).run s = .ok true s
  multiplyHint : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s
  csr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s
  user : s.regs.get? .cur_privilege = some .User
  control : ∃ fcsr, s.regs.get? .fcsr = some fcsr
  data : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ (translationMode .User).run s = .ok mode s
  fflags : (check_CSR_result 1#12 .User .CSRReadWrite).run s = .ok (.CSR_Check_OK ()) s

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
  factorArg : s.regs.get? .x11 = some c.factor
  thresholdArg : s.regs.get? .x12 = some c.threshold
  registerFile : ∀ r, (projectReg s r).isSome = true
  backAligned : Sail.BitVec.access c.back 0 = 0#1
  backOutside : ∀ site ∈ sites, addressAt c.base site.offset ≠ c.back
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
  separateFactor : buffersSeparate p c.factor c.counter 8 8
  separateThreshold : buffersSeparate p c.threshold c.counter 8 8
  separateReturn : buffersSeparate p c.back c.counter 2 8

def raisedFlags (flags : Flags) : BitVec 5 :=
  (if flags.invalid then 16 else 0) ||| (if flags.overflow then 4 else 0) |||
    (if flags.underflow then 2 else 0) ||| (if flags.inexact then 1 else 0)

def reference (c : Call) (p : Placement) (s : Machine) : Word × Flags :=
  canonical (mappedBytes (p.view s) c.counter 8) (mappedBytes (p.view s) c.factor 8)
    (mappedBytes (p.view s) c.threshold 8)

end Libp2p.Decay.RISCV64
