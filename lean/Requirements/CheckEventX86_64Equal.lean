import Requirements.CheckEventX86_64Execution

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def Results (post : Call → Cpu → Cpu → Prop) :=
  ∀ r c s, Entry r c s → ∃ xs u, Execution r c s xs u ∧ post c s u

def ReferenceClaim := Results (fun c _ u => u.regs.rax = (status c.a.q))
def ABIClaim := Results ABI
def MemoryClaim := Discv5.Baseline.Equal CheckAddr.X86_64.requirements ∧
  Results (fun c s u => Same c s u.mem)
def TerminationClaim :=
  ∀ r c s, Entry r c s → ∃ xs u, Execution r c s xs u ∧ Bounded c xs ∧
    ∀ ys v, Execution r c s ys v → v = u

/-- The same public control fields and pointers determine all observations.
    Unread event bytes, private node fields, and the old stack contents may vary. -/
def PublicTraceClaim :=
  ∀ r r' c s t, Entry r c s → Entry r' c t →
    ∃ xs u v, Execution r c s xs u ∧ Execution r' c t xs v
def DisclosureClaim := Results (fun c s u => u.regs.rax = (status c.a.q) ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 6)
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .d .b _ _ | .jcc .b _ | .jcc .ae _ | .bin .cmp .q _ _
  | .call (.rel _) | .ret => true
  | _ => false


def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    CheckAddr.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CheckEvent.X86_64
