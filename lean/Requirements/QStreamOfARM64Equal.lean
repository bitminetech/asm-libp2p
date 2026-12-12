import Requirements.QStreamOfARM64
import Proofs.Baseline

namespace Libp2p.QStreamOf.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def InState (s : State) (q : Lookup) (a : Addr) : Prop :=
  ∃ i < q.extent, a = stateAddr s i

def InWord (a p : Addr) : Prop :=
  ∃ i : Fin 8, a = p + BitVec.ofNat 64 i.val

def Protected (base : Addr) (s : State) (q : Lookup) (a : Addr) : Prop :=
  (∃ i : Fin (4 * words.length), a = base + BitVec.ofNat 64 i.val) ∨
    InState s q a ∨ InWord a (inputAddr s) ∨ InWord a (outputAddr s)

def Run (base : Addr) (s : State) (q : Lookup) (final : State) : Prop :=
  Retires (program base) (callTrace base s q) s final

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧ f.readReg64 .x0 = 0 ∧ f.mem = referenceMemory s q

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧ f.pc = s.readReg64 .lr ∧ f.sp = s.sp ∧ f.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧
    (∀ e ∈ callTrace base s q, ∀ write p size, e.2 = some (write, p, size) → ∀ i : Fin size,
        let a := p + BitVec.ofNat 64 i.val
        if write then InWord a (outputAddr s) else InState s q a ∨ InWord a (inputAddr s)) ∧
    (∀ a, ¬ InWord a (outputAddr s) → f.mem.cells a = s.mem.cells a)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧ StepsN (program base) (path q).length s f ∧
    f.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (path q).length s other → other = f) ∧
    (∀ e ∈ callTrace base s q, e.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s q).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s q w.1) →
    ∃ f, Run base s q f ∧ f.mem = referenceMemory s q ∧ f.readReg64 .x0 = 0 ∧
      Interleaves (program base) (callTrace base s q) s (applyStateWrites f slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t q r, Entry base s q → Entry base t r →
  s.readReg64 .x0 = t.readReg64 .x0 → inputAddr s = inputAddr t → outputAddr s = outputAddr t →
  q.geometry.start = r.geometry.start → q.geometry.count = r.geometry.count →
  q.map = r.map → q.handle = r.handle → q.index = r.index → q.live = r.live → q.id = r.id →
  ∃ f g, Run base s q f ∧ Run base t r g ∧ callTrace base s q = callTrace base t r

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧ f.mem = referenceMemory s q ∧ f.readReg64 .x0 = 0 ∧ ambient f = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ _
  | .str .X64 _ (.Offset _ _) | .addSubShift .W64 _ _ _ _ .LSL 0
  | .logicalShift .W32 .ORR _ _ _ .LSL 0 | .bCond .CS _ | .bCond .EQ _
  | .cbz .W32 false _ _ | .moveWide .W64 .MOVZ _ _ _
  | .dataProc3 .W64 .MADD _ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s q, Entry base s q → ∃ f, Run base s q f ∧
    StepsN (program base) (path q).length s f ∧ (callTrace base s q).length ≤ 23

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ f, Run base s q f ∧ f.trace = s.trace ∧ ambient f = ambient s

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

end Libp2p.QStreamOf.ARM64
