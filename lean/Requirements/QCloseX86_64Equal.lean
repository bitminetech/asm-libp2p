import Requirements.QCloseX86_64

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

def Run (base : Addr) (s : Cpu) (q : Input) (final : Cpu) : Prop :=
  Retires base (fullTrace base s q) s final

def CodeSafe (base address : Addr) : Prop :=
  ¬ Span base image.length address ∧ ¬ Span (callee base) QEvent.X86_64.image.length address

def EventSafe (e : Event) (address : Addr) : Prop :=
  ∀ write p n, (write, p, n) ∈ e.2 → ∀ i < n, p + BitVec.ofNat 64 i ≠ address

def Preserved (r : GPR) : Prop :=
  r ∉ ([.rax, .rcx, .rdx, .rsp, .rsi, .r8, .r9, .r10] : List GPR)

def FrameWrite (s : Cpu) (q : Input) (a : Addr) : Prop :=
  Span (privateStack s) 48 a ∨ q.fits ∧ Span s.regs.rdi q.header.size.toNat a

def Authorized (s : Cpu) (q : Input) (write : Bool) (address : Addr) (n : Nat) : Prop :=
  ∀ i < n, let a := address + BitVec.ofNat 64 i
    if write then FrameWrite s q a else
    Span (privateStack s) 56 a ∨ Span s.regs.rsi 8 a ∨ Span s.regs.rdi q.header.size.toNat a

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.regs.rax = status q ∧ final.mem = finalMemory base s q

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, Preserved r → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧
    (∀ e ∈ fullTrace base s q, ∀ write address n, (write, address, n) ∈ e.2 →
      Authorized s q write address n) ∧
    (∀ a, ¬ FrameWrite s q a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ e ∈ fullTrace base s q, e.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s q other → other = final

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List PeerWrite), slots.length = (fullTrace base s q).length + 1 →
  (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
  (∀ w ∈ slots.flatten, ∀ e ∈ fullTrace base s q, EventSafe e w.1) →
  ∃ serial, Run base s q serial ∧ serial.mem = finalMemory base s q ∧ serial.regs.rax = status q ∧
    ∃ final, Interleaves base s (fullTrace base s q) slots final ∧
      StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t q r, Entry base s q → Entry base t r →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  q.header = r.header →
  ∃ sf tf, Run base s q sf ∧ Run base t r tf ∧ fullTrace base s q = fullTrace base t r

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.regs.rax = status q ∧ final.mem = finalMemory base s q ∧
    ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .mov .q _ _ | .bin .sub .q (.reg .rsp) (.imm _) | .bin .add .q (.reg .rsp) (.imm _) |
    .bin .test .q (.reg .rax) (.reg .rax) | .jcc .ne _ | .lea .q .rdx _ |
    .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  QEvent.X86_64.instructions.all QEvent.X86_64.timingSafe = true ∧
  ∀ base s q, Entry base s q →
    ∃ final, Run base s q final ∧ (fullTrace base s q).length = (if q.fits then 35 else 23)

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.ms = none ∧ final.oracle.bits = s.oracle.bits ∧
    ambient final = ambient s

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

end Libp2p.QClose.X86_64
