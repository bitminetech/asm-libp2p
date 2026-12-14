import Requirements.QAckedX86_64
import Requirements.QStreamOfX86_64Equal

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

variable [placement : Placement]

def Run (base : Val) (s : Cpu) (q : QStreamOf.Lookup) (final : Cpu) : Prop :=
  Retires base (fullTrace base s q) s final

def Saved (r : GPR) : Prop :=
  r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR)

def AuthorizedAccess (s : Cpu) (q : QStreamOf.Lookup) (w : Bool) (p : Val) (n : Nat) : Prop :=
  (n = 8 ∧ ∃ i : Fin 15, p = slot s i ∧ (i.val = 14 → w = false)) ∨
  (n = 8 ∧ w = false ∧ (p = ack s ∨ p = ack s + 8#64)) ∨
  (w = false ∧ (n = 4 ∨ n = 8) ∧ ∃ offset, offset + n ≤ q.extent ∧ offset % n = 0 ∧
    p = field s offset) ∨
  (w = true ∧ n = 8 ∧ q.result ≠ 0 ∧ p = flight s q)

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.regs.rax = 0 ∧ final.mem = referenceMemory base s q

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.rip = returnPC s ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
    final.ms = none ∧ (∀ r, Saved r → final.regs.get r = s.regs.get r)

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧
    (∀ a, ¬ Span (frame s) 112 a → (q.result ≠ 0 → ¬ Span (flight s q) 8 a) →
      final.mem.read a = s.mem.read a) ∧
    (∀ e ∈ fullTrace base s q, ∀ p n w, (w,p,n) ∈ e.2 → AuthorizedAccess s q w p n)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.rip = returnPC s ∧
    (∀ e ∈ fullTrace base s q, e.1 ≠ returnPC s) ∧
    ∀ other, Run base s q other → other = final

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s q).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s q, PeerSafe event w.1) →
    ∃ serial, Run base s q serial ∧ serial.mem = referenceMemory base s q ∧
      ∃ final, Interleaves base s (fullTrace base s q) slots final ∧
        StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t q,
  Entry base s q → Entry base t q → node s = node t → ack s = ack t → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run base s q sf ∧ Run base t q tf ∧ fullTrace base s q = fullTrace base t q

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.regs.rax = 0 ∧
    final.mem = referenceMemory base s q ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .push .q (.reg _) | .pop .q (.reg _) | .mov .q _ _ | .lea .q _ _ | .call (.rel _) |
    .bin .sub .q _ _ | .bin .add .q _ _ | .bin .cmp .q _ _ | .bin .test .q _ _ |
    .jcc .e _ | .cmov .a .q _ _ | .bin .xor .d _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  QStreamOf.X86_64.instructions.all QStreamOf.X86_64.timingSafe = true ∧
  ∀ base s q, Entry base s q →
    ∃ final, Run base s q final ∧
      (fullTrace base s q).length = 27 + (if q.result = 0 then 0 else 7) + (QStreamOf.X86_64.path q).length ∧
      (QStreamOf.X86_64.path q).length ≤ 20

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.ms = none ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

def placedRequirements : Discv5.Baseline.Requirements where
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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@placedRequirements p)

abbrev fixedPlacement : Placement := ⟨-2512, by decide +kernel⟩

def requirements := @placedRequirements fixedPlacement

end Libp2p.QAcked.X86_64
