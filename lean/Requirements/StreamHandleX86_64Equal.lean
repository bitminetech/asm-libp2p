import Requirements.StreamHandleX86_64

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

variable [placement : Placement]

def Run (base : Val) (s : Cpu) (pick : Selection extent) (final : Cpu) : Prop :=
  Retires base (trace base s pick) s final

def AuthorizedAccess (s : Cpu) (pick : Selection extent) (write : Bool) (address : Val) (n : Nat) : Prop :=
  if write then n = 8 ∧ (address = s.regs.rdx ∨ ∀ i : Fin n,
    Span (privateStack s) 64 (address + BitVec.ofNat 64 i.val))
  else (n = 8 ∧ (address = s.regs.rsi ∨ address = s.regs.rdi + 1312#64 ∨
    ∀ i : Fin n, Span (privateStack s) 72 (address + BitVec.ofNat 64 i.val))) ∨
    (n = 4 ∧ address = s.regs.rdi + inputOffset pick ∧
      ∀ i : Fin n, Span s.regs.rdi extent (address + BitVec.ofNat 64 i.val))

def Preserved (r : GPR) : Prop := r ∉ ([.rax, .rcx, .rsi, .rsp] : List GPR)

def ReferenceClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.regs.rax = 0 ∧ final.mem = returnMemory base s pick ∧
    final.mem.readSize .q s.regs.rdx = result s pick

def ABIClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, Preserved r → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    (∀ a, ¬ Span (privateStack s) 64 a → ¬ Span s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ trace base s pick, ∀ write address n,
      (write, address, n) ∈ event.2 → AuthorizedAccess s pick write address n

def TerminationClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ trace base s pick, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s pick other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (trace base s pick).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s pick, PeerSafe event w.1) →
    ∃ serial, Run base s pick serial ∧ serial.mem = returnMemory base s pick ∧
      ∃ final, Interleaves base s (trace base s pick) slots final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent pick,
  Entry base s extent pick → Entry base t extent pick →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run base s pick sf ∧ Run base t pick tf ∧ trace base s pick = trace base t pick

def DisclosureClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.regs.rax = 0 ∧ final.mem = returnMemory base s pick ∧
    ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .bin .add .q (.reg .rsp) (.imm _) | .bin .sub .q (.reg .rsp) (.imm _) |
    .mov .q _ _ | .lea .q .rsi _ | .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Handle.X86_64.instructions.all Handle.X86_64.timingSafe = true ∧
  ∀ base s extent pick, Entry base s extent pick →
    ∃ final, Run base s pick final ∧ (trace base s pick).length = 23

def EffectsClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@requirements p)

end Libp2p.StreamHandle.X86_64
