import Requirements.GossipInReadyX86_64
import Models.VarintLengthX86_64Trace

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

def ReferenceClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧ t.regs.rax = status ∧
    t.mem.readSize .q (input s).inboundAddress = (input s).streamIndex ∧
    t.mem.readSize .q (input s).flagsAddress = resetNegotiation ((input s).read (input s).flagsAddress)

def ABIClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧ t.rip = callerReturn s ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ r : GPR, r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR) →
      t.regs.get r = s.regs.get r)

def AllowedData (s : Cpu) (a : Addr) (write : Bool) : Prop :=
  Span (frame s) 48 a ∨ Span (input s).inboundAddress 8 a ∨ Span (input s).flagsAddress 8 a ∨
    write = false ∧ (Span (stateAddr s) (input s).bytes a ∨ Span (queryAddr s) 8 a ∨
      Span (slot s 6) 8 a)

def MemoryClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧
    (∀ event ∈ fullTrace base s, ∀ w p n, (w,p,n) ∈ event.2 →
      ∀ i : Fin n, AllowedData s (p + BitVec.ofNat 64 i.val) w) ∧
    (∀ a, ¬ Span (frame s) 48 a → ¬ Span (input s).inboundAddress 8 a → ¬ Span (input s).flagsAddress 8 a →
      t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧ t.rip = callerReturn s ∧
    (∀ e ∈ fullTrace base s, e.1 ≠ callerReturn s) ∧
    (∀ u, Run rights base s u → u = t)

def ConcurrencyClaim : Prop := ∀ rights base s, Entry rights base s →
  ∀ slots : List (List PeerWrite), slots.length = (fullTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ t u, Run rights base s t ∧ t.mem = finalMemory base s ∧
      Interleaves rights base (fullTrace base s) slots s u ∧
      StateEq (applyStateWrites t slots.flatten) u ∧
      (∀ a, Span (stateAddr s) (input s).bytes a → u.mem.read a = t.mem.read a)

def PublicAgreement (s t : Cpu) : Prop :=
  stateAddr s = stateAddr t ∧ queryAddr s = queryAddr t ∧ s.regs.rsp = t.regs.rsp ∧
  callerReturn s = callerReturn t ∧ (input s).streamOffset = (input t).streamOffset ∧
  (input s).peerOffset = (input t).peerOffset

def PublicTraceClaim : Prop := ∀ rights base s t, Entry rights base s → Entry rights base t →
  PublicAgreement s t →
  ∃ sf tf, Run rights base s sf ∧ Run rights base t tf ∧ fullTrace base s = fullTrace base t

def DisclosureClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧ t.mem = finalMemory base s ∧ t.regs.rax = status ∧
    ambient t = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .lea .q _ _
  | .bin .sub .q (.reg .rsp) (.imm 40)
  | .bin .add .q (.reg .rsp) (.imm 40)
  | .bin .add .q (.reg .rax) (.mem _)
  | .bin .and .q (.mem _) (.imm (-113))
  | .bin .xor .d (.reg .rax) (.reg .rax) | .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  PeerAt.X86_64.instructions.all PeerAt.X86_64.timingSafe = true ∧
  StreamIndex.X86_64.instructions.all StreamIndex.X86_64.timingSafe = true ∧
  ∀ rights base s, Entry rights base s → ∃ t, Run rights base s t ∧
    (fullTrace base s).length = 35

def EffectsClaim : Prop := ∀ rights base s, Entry rights base s →
  ∃ t, Run rights base s t ∧ t.ms = none ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits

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

end Libp2p.GossipInReady.X86_64
