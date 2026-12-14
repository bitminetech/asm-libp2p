import Requirements.QEvDropX86_64

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites)

def Run (base : Val) (s : Cpu) (records : Events) (accepted : Nat) (t : Cpu) : Prop :=
  Retires base (trace base s records accepted) s t

def ReferenceClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧
    accepts (remaining records accepted)

def ABIClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧
    (∀ e ∈ trace base s records accepted, accessAllowed s records accepted e) ∧
    referenceMatch s t records accepted

def TerminationClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ t.rip = returnedTo s ∧
    (∀ e ∈ trace base s records accepted, e.pc ≠ returnedTo s) ∧
    (∀ other, Run base s records accepted other → other = t) ∧
    (trace base s records accepted).length ≤ 63 + 7 * records.length + 8 * byteCount (remaining records accepted)

def PeerSafe (base : Val) (s : Cpu) (address : Val) : Prop :=
  ¬Span base image.length address ∧ ¬Span (callee base) Copy.X86_64.image.length address ∧
  ¬Span (frame s) 88 address ∧ ¬Span (inputAddress s) 8 address ∧
  ¬Span (stateAddress s) (partOffset + capacity) address

def ConcurrencyClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∀ slots : List (List PeerWrite), slots.length = (trace base s records accepted).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe base s w.1) →
    ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧
      ∃ final, Interleaves base s (trace base s records accepted) slots final ∧
        VarintLength.X86_64.StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t records others accepted,
  Entry base s records accepted → Entry base t others accepted →
  stateAddress s = stateAddress t → inputAddress s = inputAddress t → s.regs.rsp = t.regs.rsp →
  records.map List.length = others.map List.length →
  ∃ sf tf, Run base s records accepted sf ∧ Run base t others accepted tf ∧
    trace base s records accepted = trace base t others accepted

def DisclosureClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧ ambient t = ambient s

def timingSafe (instr : Instr) : Bool :=
  match instr.op with
  | .mov .. | .lea .. | .jcc .. | .jmp (.rel _) | .call (.rel _) | .ret => true
  | .bin .add .. | .bin .sub .. | .bin .xor .. | .bin .cmp .. | .bin .test .. | .un .dec .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Copy.X86_64.instructions.all Copy.X86_64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ t.ms = s.ms ∧ ambient t = ambient s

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

end Libp2p.QEvDrop.X86_64
