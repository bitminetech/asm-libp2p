import Requirements.QResetX86_64
import Requirements.QEventX86_64Equal

namespace Libp2p.QReset.X86_64

variable [placement : Placement]

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

def Run (base : Val) (s : Cpu) (q : Input) (t : Cpu) : Prop :=
  Retires base (fullTrace base s q) s t

def QueueWrites (s : Cpu) (q : Input) (a : Val) : Prop :=
  q.fits ∧ (Span (queue s 16) 8 a ∨ Span (queue s (reservation q).offset) 32 a)

def Authorized (s : Cpu) (q : Input) (a : Val) (write : Bool) : Prop :=
  Span (stack s) 88 a ∨
    if write then QueueWrites s q a else
      Span (s.regs.rsi) 8 a ∨ Span s.regs.rdi q.header.size.toNat a

def CodeSafe (base address : Val) : Prop :=
  ¬ Span base image.length address ∧ ¬ Span (leaf base) QEvent.X86_64.image.length address

def PeerSafe (event : Event) (a : Val) : Prop :=
  ∀ w p n, (w, p, n) ∈ event.2 → ∀ i < n, p + BitVec.ofNat 64 i ≠ a

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.regs.rax = status q ∧ t.mem = finalMemory base s q

def Clobbered (r : GPR) : Prop :=
  r ∈ [GPR.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .rsp]

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
    ∀ r, ¬ Clobbered r → t.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧
    (∀ e ∈ fullTrace base s q, ∀ w p n, (w, p, n) ∈ e.2 → ∀ i : Fin n,
      Authorized s q (p + BitVec.ofNat 64 i.val) w) ∧
    (∀ a, ¬ Span (stack s) 88 a → ¬ QueueWrites s q a → t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ e ∈ fullTrace base s q, e.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    (∀ other, Run base s q other → other = t)

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s q).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1 ∧
      ¬ Span (stack s) 88 w.1 ∧ ¬ Span s.regs.rdi q.header.size.toNat w.1 ∧ ¬ Span s.regs.rsi 8 w.1) →
    ∃ t, Run base s q t ∧ t.mem = finalMemory base s q ∧ t.regs.rax = status q ∧
      ∃ final, Interleaves base s (fullTrace base s q) slots final ∧ StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t q r, Entry base s q → Entry base t r →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → q.header = r.header →
  ∃ sf tf, Run base s q sf ∧ Run base t r tf ∧ fullTrace base s q = fullTrace base t r

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.regs.rax = status q ∧
    t.mem = finalMemory base s q ∧ ambient t = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .bin .test .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _
  | .jcc .ne _ | .lea .q _ _ | .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  QEvent.X86_64.instructions.all QEvent.X86_64.timingSafe = true ∧
  ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ (fullTrace base s q).length = if q.fits then 35 else 23

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.ms = none ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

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

end Libp2p.QReset.X86_64
