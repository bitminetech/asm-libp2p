import Requirements.PeerARM64
import Proofs.Baseline

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement]

def Run (base : Val) (s : State) (g : Geometry) (final : State) : Prop :=
  Retires base (fullTrace base s g) s final

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory s g ∧ final.mem.read64 (output s) = result s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧ (∀ i : BitVec 5, 10 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (∀ a, ¬ Span (frame s) 80 a → ¬ Span (output s) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ e ∈ fullTrace base s g, ∀ p n w, (p,n,w) ∈ e.2 → AuthorizedAccess s extent p n w)

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s g, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s g other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, PeerSafe event w.1) →
    ∃ final, Run base s g final ∧ final.mem = finalMemory s g ∧
      Interleaves base s (fullTrace base s g) slots (applyStateWrites final slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  node s = node t → input s = input t → output s = output t → s.sp = t.sp →
  handle s = handle t →
  (Slot.low32 (handle s) < Slot.countWord (slotTable g) →
    headerAt s (Slot.offsetWord (slotTable g) (handle s)) =
    headerAt t (Slot.offsetWord (slotTable g) (handle t))) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory s g ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr _ _ _ _ _ | .str _ _ _
  | .logicalShift _ _ _ _ _ _ _ | .cbz _ _ _ _ | .condSelect _ _ _ _ _ _
  | .addSubShift .W64 .ADD _ _ _ _ _ | .addSubImm .W32 .SUBS _ _ _ false
  | .addSubImm .W64 .ADD _ _ _ false | .moveWide _ _ _ _ _ | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Slot.ARM64.instructions.all Slot.ARM64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ (fullTrace base s g).length = 19 + (if rawResult s g = 0 then 0 else 5) +
      (if Slot.low32 (handle s) < Slot.countWord (slotTable g) then
        let record := headerAt s (Slot.offsetWord (slotTable g) (handle s))
        if Slot.low32 record = Slot.high32 (handle s) then
          if Slot.high32 record = 0#64 then 18 else 19
        else 16
      else 9)

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@requirements p)

end Libp2p.Peer.ARM64
