import Requirements.QCloseARM64

namespace Libp2p.QClose.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def Run (base : Addr) (s : State) (q : Input) (t : State) : Prop :=
  Retires base (fullTrace base s q) s t

def QueueWrites (s : State) (q : Input) (a : Addr) : Prop :=
  q.fits ∧ (Span (queueWord s 16) 8 a ∨ Span (queueWord s (reservation q).offset) 32 a)

def Authorized (s : State) (q : Input) (a : Addr) (write : Bool) : Prop :=
  Span (frame s) 64 a ∨
    if write then QueueWrites s q a else
      Span (inputAddress s) 8 a ∨ Span (events s) q.header.size.toNat a

def PeerSafe (event : Access) (a : Addr) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ p n w, (p, n, w) ∈ event.2 → ¬ Span p n a

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.readReg64 .x0 = status q ∧ t.mem = finalMemory s q

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧
    (∀ e ∈ fullTrace base s q, ∀ p n w, (p, n, w) ∈ e.2 → ∀ i : Fin n,
      Authorized s q (p + BitVec.ofNat 64 i.val) w) ∧
    (∀ a, ¬ Span (frame s) 64 a → ¬ QueueWrites s q a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s q, e.1 ≠ s.readReg64 .lr) ∧
    (∀ other, Run base s q other → other = t)

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s q).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s q, PeerSafe event w.1) →
    ∃ t, Run base s q t ∧ t.mem = finalMemory s q ∧ t.readReg64 .x0 = status q ∧
      Interleaves base s (fullTrace base s q) slots (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t q r, Entry base s q → Entry base t r →
  events s = events t → inputAddress s = inputAddress t → s.sp = t.sp → q.header = r.header →
  ∃ sf tf, Run base s q sf ∧ Run base t r tf ∧ fullTrace base s q = fullTrace base t r

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.readReg64 .x0 = status q ∧
    t.mem = finalMemory s q ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 true .x0 _ | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  QEvent.ARM64.instructions.all QEvent.ARM64.timingSafe = true ∧
  ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ (fullTrace base s q).length = if q.fits then 36 else 23

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ t, Run base s q t ∧ t.trace = s.trace ∧ ambient t = ambient s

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

end Libp2p.QClose.ARM64
