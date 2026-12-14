import Requirements.AppStreamX86_64

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

variable [placement : Placement] [inner : Stream.X86_64.Placement]

def Run (base : Val) (s : Cpu) (g : Geometry) (final : Cpu) : Prop :=
  Retires base (trace base s g) s final

def AuthorizedAccess (s : Cpu) (extent : Nat) (write : Bool) (address : Val) (n : Nat) : Prop :=
  n = 8 ∧ (if write then address = s.regs.rdx ∨ Span (wholeFrame s) 128 address else
    address = s.regs.rsi ∨ Span (wholeFrame s) 136 address ∨
    ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧ address = s.regs.rdi + BitVec.ofNat 64 offset)

def Preserved (r : GPR) : Prop :=
  r ∉ ([.rax, .rcx, .rdx, .rdi, .rsi, .r8, .r9, .r10, .rsp] : List GPR)

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = 0 ∧ final.mem = finalMemory base s g ∧
    final.mem.readSize .q s.regs.rdx = result s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, Preserved r → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (∀ a, ¬ Span (wholeFrame s) 128 a → ¬ Span s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ trace base s g, ∀ write address n,
      (write, address, n) ∈ event.2 → AuthorizedAccess s extent write address n

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ trace base s g, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s g other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (trace base s g).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s g, PeerSafe event w.1) →
    ∃ serial, Run base s g serial ∧ serial.mem = finalMemory base s g ∧
      ∃ final, Interleaves base s (trace base s g) slots final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  handle s = handle t →
  (∀ off, off + 8 ≤ extent → off % 8 = 0 → wordAt s off = wordAt t off) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ trace base s g = trace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = 0 ∧ final.mem = finalMemory base s g ∧
    ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .bin .add .q (.reg .rsp) (.imm _) | .bin .sub .q (.reg .rsp) (.imm _) |
    .bin .test .q _ _ | .bin .cmp .q _ _ | .bin .xor .d (.reg .rax) (.reg .rax) |
    .mov .q _ _ | .lea .q .rdx _ | .jcc .e _ | .jcc .ne _ | .call (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Stream.X86_64.instructions.all Stream.X86_64.timingSafe = true ∧
  Slot.X86_64.instructions.all Slot.X86_64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
    ∃ final, Run base s g final ∧
      (trace base s g).length = 5 + (Stream.X86_64.trace (leaf base) (invoke s) g).length +
        (if live s g = 0 then 9 else
          if wordAt s (live s g + kindField) ≠ applicationKind then 12 else
            if reported (wordAt s (live s g + flagsField)) then 13 else 14)

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

def PlacementClaim : Prop := ∀ (p : Placement) (inner : Stream.X86_64.Placement),
  Discv5.Baseline.Equal (@placedRequirements p inner)

abbrev fixedPlacement : Placement := ⟨-37248, by decide +kernel⟩
abbrev fixedStream : Stream.X86_64.Placement := ⟨-128, by decide +kernel⟩

def requirements := @placedRequirements fixedPlacement fixedStream

end Libp2p.AppStream.X86_64
