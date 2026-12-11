import Requirements.SlotARM64
import Proofs.Baseline

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)

/-- Architectural execution of the linked leaf from the checked entry state. -/
def Run (base : Val) (s : State) (table : Table) (final : State) : Prop :=
  Retires base (trace base s table) s final

def ReferenceClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s table ∧
    final.mem.read64 (s.readReg64 x3) = result s table

def ABIClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, 9 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    (∀ a, ¬ InBytes a (s.readReg64 x3) 8 → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ trace base s table, ∀ address n write,
      event.2 = some (address, n, write) →
      n = 8 ∧ (if write then address = (s.readReg64 x3) else
        address = (s.readReg64 x2) ∨ address = (s.readReg64 .x1) ∨
        address = (s.readReg64 .x1) + 8 ∨ address = (s.readReg64 .x1) + 16 ∨
        ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
          address = (s.readReg64 .x0) + BitVec.ofNat 64 offset))

def TerminationClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ event ∈ trace base s table, event.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s table other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (trace base s table).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ∀ event ∈ trace base s table, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s table, ∀ address n write,
      event.2 = some (address, n, write) →
      ∀ i : Fin n, address + BitVec.ofNat 64 i.val ≠ w.1) →
    ∃ serial, Run base s table serial ∧ serial.mem = referenceMemory s table ∧
      Interleaves base (trace base s table) s (applyStateWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent table,
  Entry base s extent table → Entry base t extent table →
  (s.readReg64 .x0) = (t.readReg64 .x0) →
  (s.readReg64 .x1) = (t.readReg64 .x1) →
  (s.readReg64 x2) = (t.readReg64 x2) →
  (s.readReg64 x3) = (t.readReg64 x3) →
  handle s = handle t →
  (low32 (handle s) < countWord table → header s table = header t table) →
  ∃ sf tf, Run base s table sf ∧ Run base t table tf ∧ trace base s table = trace base t table

def DisclosureClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s table ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr _ _ _ _ _ | .str _ _ _ | .logicalShift _ _ _ _ _ _ _
  | .moveWide _ _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .bCond _ _
  | .dataProc3 .W64 .MADD _ _ _ _ | .bitfield _ _ _ _ _ _ | .cbz _ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s extent table, Entry base s extent table →
    ∃ final, Run base s table final ∧
      (trace base s table).length =
        if low32 (handle s) < countWord table then
          if low32 (header s table) = high32 (handle s) then
            if high32 (header s table) = 0 then 18 else 19
          else 16
        else 9

def EffectsClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.Slot.ARM64
