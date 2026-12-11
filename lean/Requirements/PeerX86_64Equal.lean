import Requirements.PeerX86_64

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

variable [placement : Placement]

def Run (base : Val) (s : Cpu) (g : Geometry) (final : Cpu) : Prop :=
  Retires base (trace base s g) s final

def AuthorizedAccess (s : Cpu) (extent : Nat) (write : Bool) (address : Val) (n : Nat) : Prop :=
  (n = 8 ∧ (if write then address = s.regs.rdx ∨ Span (privateStack s) 96 address else
    address = s.regs.rsi ∨ Span (privateStack s) 104 address ∨
    ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧ address = s.regs.rdi + BitVec.ofNat 64 offset)) ∨
  (write = false ∧ n = 4 ∧ ∃ offset : Nat,
    offset + 4 ≤ extent ∧ offset % 4 = 0 ∧ address = s.regs.rdi + BitVec.ofNat 64 offset)

def Preserved (r : GPR) : Prop :=
  r ∉ ([.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .rsp] : List GPR)

def traceState (s : Cpu) : Cpu :=
  { s with regs := { s.regs with
    rsi := descriptor s
    rdx := s.regs.rsi
    rcx := slot s 7
    rsp := privateStack s } }

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = 0 ∧ final.mem = returnMemory base s g ∧
    final.mem.readSize .q s.regs.rdx = result s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, Preserved r → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (∀ a, ¬ Span (privateStack s) 96 a → ¬ Span s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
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
    ∃ serial, Run base s g serial ∧ serial.mem = returnMemory base s g ∧
      ∃ final, Interleaves base s (trace base s g) slots final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  Slot.X86_64.handle (traceState s) = Slot.X86_64.handle (traceState t) →
  (Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g) →
    Slot.X86_64.header (traceState s) (slotTable g) = Slot.X86_64.header (traceState t) (slotTable g)) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ trace base s g = trace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.regs.rax = 0 ∧ final.mem = returnMemory base s g ∧
    ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .bin .add .q (.reg .rsp) (.imm _) | .bin .sub .q (.reg .rsp) (.imm _) |
    .mov .q _ _ | .lea .q _ _ | .call (.rel _) | .ret => true
  | .bin .test .q (.reg .rax) (.reg .rax) | .bin .add .q (.reg .rcx) (.reg .rax) |
    .bin .xor .d (.reg _) (.reg _) | .bin .cmp .d (.mem _) (.imm _) |
    .jcc .e _ | .cmov .ne .q .rax (.reg .rdx) => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Slot.X86_64.instructions.all Slot.X86_64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
    ∃ final, Run base s g final ∧ (trace base s g).length = (20 + (if rawResult s g = 0#64 then 0 else 5)) +
      (if Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g) then
        if Slot.low32 (Slot.X86_64.header (traceState s) (slotTable g)) =
            Slot.high32 (Slot.X86_64.handle (traceState s)) then
          if Slot.high32 (Slot.X86_64.header (traceState s) (slotTable g)) = 0 then 16 else 17
        else 14
      else 8)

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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@requirements p)

end Libp2p.Peer.X86_64
