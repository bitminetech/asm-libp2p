import Requirements.OnSentX86_64
import Requirements.ConnX86_64Equal

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

def Run (base : Val) (s : Cpu) (g : Conn.Geometry) (final : Cpu) : Prop :=
  Retires base (fullTrace base s g) s final

def AuthorizedAccess (s : Cpu) (extent : Nat) (g : Conn.Geometry) (write : Bool) (address : Val) (n : Nat) : Prop :=
  n = 8 ∧ (if write then Span (extentStack s) 128 address ∨
    ∃ update, reference (request s g) (wordsAt s) = some update ∧
      update.address + 8 ≤ extent ∧ update.address % 8 = 0 ∧ address = stateWord s update.address
    else Span (extentStack s) 136 address ∨ address = s.regs.rsi + 16#64 ∨
      address = s.regs.rsi + 24#64 ∨
      ∃ offset, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧ address = stateWord s offset)

def Modified (s : Cpu) (g : Conn.Geometry) (a : Val) : Prop :=
  ∃ update, reference (request s g) (wordsAt s) = some update ∧ Span (stateWord s update.address) 8 a

abbrev Preserved := Conn.X86_64.Preserved

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = status (reference (request s g) (wordsAt s)) ∧
    final.mem = finalMemory base s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, Preserved r → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (∀ a, ¬ Span (extentStack s) 128 a → ¬ Modified s g a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ fullTrace base s g, ∀ write address n,
      (write, address, n) ∈ event.2 → AuthorizedAccess s extent g write address n

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ fullTrace base s g, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s g other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, PeerSafe event w.1) →
    ∃ serial, Run base s g serial ∧ serial.mem = finalMemory base s g ∧
      ∃ final, Interleaves base s (fullTrace base s g) slots final ∧ StateEq (applyStateWrites serial slots.flatten) final

def Public (s t : Cpu) (g : Conn.Geometry) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rsp = t.regs.rsp ∧
    (request s g).event.connection = (request t g).event.connection ∧
    ∀ i < g.count, wordsAt s (g.start + i * Conn.stride) = wordsAt t (g.start + i * Conn.stride)

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g → Public s t g →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = status (reference (request s g) (wordsAt s)) ∧
    final.mem = finalMemory base s g ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .test .q _ _ | .bin .cmp .q _ _ |
    .bin .xor .d (.reg .rax) (.reg .rax) | .cmov .a .q .rdx (.reg .rcx) |
    .mov .q _ _ | .mov .d (.reg .rax) (.imm _) | .lea .q _ _ | .jcc .e _ |
    .jmp (.rel _) | .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Conn.X86_64.instructions.all Conn.X86_64.timingSafe = true ∧
  Slot.X86_64.instructions.all Slot.X86_64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
    ∃ final, Run base s g final ∧
      (fullTrace base s g).length = 6 + (Conn.X86_64.trace (conn base) (calleeEntryState base s) g).length +
        (match reference (request s g) (wordsAt s) with | none => 6 | some _ => 15)

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

end Libp2p.OnSent.X86_64
