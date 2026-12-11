import Models.ByteEqualityX86_64Contract
import Proofs.VarintPutX86_64Concurrency

namespace Libp2p.ByteEquality.X86_64

open X86 Discv5.Baseline
open Libp2p.VarintLength.X86_64 (ambient)
open Libp2p.VarintPut.X86_64 (StateEq applyStateWrites)

def jobRegion (s : Cpu) : Region := ⟨s.regs.rdi, 40⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.rcx, 8⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = sitePC base 0
  live : s.ms = none
  imageLoaded : ImageLoaded base s.mem
  branchPC : ∀ i, canonical (sitePC base i) = true
  returnCanonical : canonical (returnAddress s) = true
  returnOutside : ∀ i, returnAddress s ≠ sitePC base i
  stackAlign : s.regs.rsp.toNat % 16 = 8
  jobAlign : s.regs.rdi.toNat % 8 = 0
  leftAlign : s.regs.rsi.toNat % 8 = 0
  rightAlign : s.regs.rdx.toNat % 8 = 0
  resultAlign : s.regs.rcx.toNat % 8 = 0
  jobFit : (jobRegion s).Valid
  leftFit : (leftRegion s).Valid
  rightFit : (rightRegion s).Valid
  resultFit : (resultRegion s).Valid
  stackFit : (stackRegion s).Valid
  outputApartJob : (resultRegion s).Disjoint (jobRegion s)
  outputApartLeft : (resultRegion s).Disjoint (leftRegion s)
  outputApartRight : (resultRegion s).Disjoint (rightRegion s)
  codeApart : CodeApart base s.regs.rcx
  returnApart : ReturnApart s.regs.rsp s.regs.rcx

def trace (s : Cpu) := logEvents (callSites (descriptor s)) s

def Serial (base : Val) (s t : Cpu) : Prop :=
  Observed base (returnAddress s) (callSites (descriptor s)) (trace s) s t

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Saves s t ∧ ambient t = ambient s

def Fits (r : Region) (a : Access) : Prop :=
  ∀ i < a.2.2, a.2.1.toNat + i < 2 ^ 64 ∧
    r.base.toNat ≤ a.2.1.toNat + i ∧ a.2.1.toNat + i < r.base.toNat + r.size

def InBounds (s : Cpu) (a : Access) : Prop :=
  if a.1 then Fits (resultRegion s) a
  else Fits (jobRegion s) a ∨ Fits (leftRegion s) a ∨ Fits (rightRegion s) a ∨ Fits (stackRegion s) a

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ t.mem = resultMemory s ∧ t.regs.rax = expectedStatus s

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    (∀ e ∈ trace s, ∀ a ∈ access e, InBounds s a) ∧
    (∀ a, ¬ (resultRegion s).Contains a → t.mem.read a = s.mem.read a)

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ t.rip = returnAddress s ∧
    BeforeReturn base (returnAddress s) (trace s).length s t ∧
    (trace s).length ≤ 29 + 9 * (descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s → ∀ slots : List (List Peer), slots.length = (trace s).length + 1 →
    (∀ w ∈ slots.flatten, SparesImage base w) →
    (∀ w ∈ slots.flatten, ∀ e ∈ trace s, Spares w e) →
    ∃ t u, Serial base s t ∧ ABI s t ∧ t.mem = resultMemory s ∧ t.regs.rax = expectedStatus s ∧
      Scheduled base (returnAddress s) slots (callSites (descriptor s)) (trace s) s u ∧
      StateEq (applyStateWrites t slots.flatten) u

def PublicTraceClaim : Prop :=
  ∀ base s t, Entry base s → Entry base t → descriptor s = descriptor t →
    s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
    s.regs.rcx = t.regs.rcx → s.regs.rsp = t.regs.rsp → trace s = trace t

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t ∧
    t.mem = resultMemory s ∧ t.regs.rax = expectedStatus s ∧
    ((descriptor s).toJob.Valid → t.regs.r8 = 0#64 ∧ t.regs.r9 = 0#64 ∧ clearedFlags t.flags)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .movx .. | .bin .. | .un .. | .jcc .. | .jmp .. | .setcc .. | .ret => true
  | _ => false

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s ∧ t.ms = none

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ TerminationClaim
  effects := EffectsClaim

end Libp2p.ByteEquality.X86_64
