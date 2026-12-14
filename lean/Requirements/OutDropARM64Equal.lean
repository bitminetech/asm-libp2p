import Requirements.OutDropARM64

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def Run (base : Addr) (s t : State) : Prop := Retires base (trace base s) s t

def Result (s t : State) : Prop :=
  t.readReg64 .x0 = BitVec.ofNat 64 (status (length s) (count s)) ∧
  t.mem.read64 (state s) = BitVec.ofNat 64 (remaining (length s) (count s)) ∧
  ∀ i : Fin capacity,
    UInt8.ofBitVec (t.mem.read8 (state s + 8#64 + BitVec.ofNat 64 i.val)) =
      payload (bytes s) (length s) (count s) i.val

def StateWrite (s : State) (a : Addr) : Prop :=
  accepts (length s) (count s) ∧
    (Span (state s) 8 a ∨ Span (state s + 8#64) (length s - count s) a)

def Authorized (s : State) (a : Addr) (write : Bool) : Prop :=
  Span (frame s) 96 a ∨
    if write then StateWrite s a else
      Span (input s) 8 a ∨ Span (state s) (8 + capacity) a

def PeerSafe (event : Event) (a : Addr) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ access ∈ event.2, ¬ Span access.address access.count a

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
  ∀ i : BitVec 5, 12 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ Result s t ∧
    (accepts (length s) (count s) →
      sequence (fun i => UInt8.ofBitVec (t.mem.read8 (state s + 8#64 + BitVec.ofNat 64 i)))
          (remaining (length s) (count s)) =
        (sequence (bytes s) (length s)).drop (count s))

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ t, Run base s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ event ∈ trace base s, ∀ access ∈ event.2, ∀ i : Fin access.count,
      Authorized s (access.address + BitVec.ofNat 64 i.val) access.write) ∧
    (∀ a, ¬ Span (frame s) 96 a → ¬ StateWrite s a → t.mem.read8 a = s.mem.read8 a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧
    (∀ event ∈ trace base s, event.1 ≠ s.readReg64 .lr) ∧
    (∀ other, Run base s other → other = t)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List Peer),
    slots.length = (trace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s, PeerSafe event w.1) →
    ∃ t, Run base s t ∧ Result s t ∧
      Interleaves base (trace base s) slots s (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  input s = input t → state s = state t → s.sp = t.sp →
  length s = length t → count s = count t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ trace base s = trace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ Result s t ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .bCond .HI _ | .b _
  | .bl _ | .cbz .W64 _ .x0 _ | .ret .lr => true
  | other => Copy.ARM64.timingSafe other

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Copy.ARM64.instructions.all Copy.ARM64.timingSafe = true ∧
  ∀ base s, Entry base s → ∃ t, Run base s t ∧
    (trace base s).length ≤ 59 + 6 * (length s - count s)

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.trace = s.trace ∧ ambient t = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.OutDrop.ARM64
