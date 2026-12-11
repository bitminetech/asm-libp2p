import Proofs.Baseline
import Models.PBSizeX86_64

namespace Libp2p.PBSize.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

def fieldInput (s : Cpu) : UInt64 := UInt64.ofNat (s.mem.readSize .q s.regs.rdi).toNat
def lengthInput (s : Cpu) : UInt64 := UInt64.ofNat (s.mem.readSize .q s.regs.rsi).toNat
def invocationPath (s : Cpu) : List (Fin 23) := callPath (fieldInput s) (lengthInput s)
def trace (s : Cpu) : List (Fin 23 × Option Val) := publicTrace (accessRegs s.regs) (invocationPath s)
def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  resident : ImageLoaded base s.mem
  running : s.ms = none
  alignment : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧
    s.regs.rdx.toNat % 8 = 0 ∧ s.regs.rsp.toNat % 8 = 0
  branchCanonical : ∀ off : Val, off ∈ ([22, 40, 58, 69] : List Val) → canonical (base + off) = true
  returnCanonical : canonical (returnAddress s) = true
  disjoint : ∀ i < 8, let byte := s.regs.rdx + BitVec.ofNat 64 i
    Outside base image.length byte ∧ Outside s.regs.rdi 8 byte ∧ Outside s.regs.rsi 8 byte ∧
      Outside s.regs.rsp 8 byte
  returnOutside : ∀ i : Fin 23, sitePC base i ≠ returnAddress s

def Serial (base : Val) (s t : Cpu) : Prop := Observed base (trace s) s t

def WireLength (field length : UInt64) : Nat :=
  (EthLib.Networking.Encoding.Protobuf.encodeKey field.toNat 2).length +
    (EthLib.Networking.Encoding.Varint.encode length).length + length.toNat

def Output (s t : Cpu) (n : Nat) : Prop :=
  if n < 2^64 then t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 n
  else t.regs.rax = 5 ∧ t.mem.readSize .q s.regs.rdx = s.mem.readSize .q s.regs.rdx

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  preserved t.regs = preserved s.regs

def Allowed (base : Val) (s : Cpu) (a : Val) : Prop :=
  Safe base (trace s) a ∧ Outside s.regs.rdx 8 a

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Output s t (WireLength (fieldInput s) (lengthInput s))

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    ∀ a, Outside s.regs.rdx 8 a → t.mem.read a = s.mem.read a

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    FirstReturn base (returnAddress s) (invocationPath s) s t ∧ (invocationPath s).length ≤ 105

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s →
    ∀ slots : List Writes, slots.length = (invocationPath s).length + 1 →
    (∀ w ∈ slots.flatten, Allowed base s w.1) →
    ∃ serial final, Serial base s serial ∧ Interleaves base (trace s) slots s final ∧
      StateEq (applyStateWrites serial slots.flatten) final ∧ ABI s final ∧
      Output s final (WireLength (fieldInput s) (lengthInput s))

def PublicTraceClaim : Prop :=
  ∀ base s t, Entry base s → Entry base t →
    fieldInput s = fieldInput t → lengthInput s = lengthInput t →
    accessRegs s.regs = accessRegs t.regs → returnAddress s = returnAddress t →
    ∃ a b, Serial base s a ∧ Serial base t b ∧ trace s = trace t

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s ∧
    Output s t (WireLength (fieldInput s) (lengthInput s)) ∧
    ∀ a, Outside s.regs.rdx 8 a → t.mem.read a = s.mem.read a

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .un .. | .shift .. | .jcc .. | .jmp .. | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s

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

end Libp2p.PBSize.X86_64
