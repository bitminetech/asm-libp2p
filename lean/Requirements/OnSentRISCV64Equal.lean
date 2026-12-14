import Requirements.OnSentRISCV64
import Requirements.SlotRISCV64Equal
import Proofs.Baseline

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (applyPeerWrites patchByte)

inductive Interleaves (c : Call) (p : Mapping) : Machine → List Event → List (List Peer) → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.returnPC) (last : List Peer)
      (allowed : ∀ w ∈ last, PeerSafe c p w.1) :
      Interleaves c p s [] [last] (applyPeerWrites s last)
  | step (cpu : Step c event (applyPeerWrites s first) after)
      (allowed : ∀ w ∈ first, PeerSafe c p w.1)
      (rest : Interleaves c p after es later t) :
      Interleaves c p s (event :: es) (first :: later) t

def Run (c : Call) (p : Mapping) (s final : Machine) : Prop := Retires c (fullTrace c p s) s final

abbrev AcrossEntries (claim : Call → Mapping → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s


def Written (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∃ before : Machine, Outside p s before [c.frame] ∧
    t.mem = match c.change p s with
    | none => before.mem
    | some update => (VarintLength.RISCV64.patchWord before
        (p.physical (c.stateWord update.address)) update.value).mem

def ResultWord (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ update, c.change p s = some update →
    mappedBytes (p.view t) (c.stateWord update.address) 8 = update.value

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some (status (c.change p s)) ∧
    Written c p s final ∧ ResultWord c p s final

def ABIClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.returnPC ∧
    final.regs.get? .x1 = some c.returnPC ∧ final.regs.get? .x2 = some c.stack ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Written c p s final ∧ RAMFrame p.ordinary s final ∧
    ∀ e ∈ fullTrace c p s, ∀ a width, (e.exposed c).data = some (a, width) →
      width = 8 ∧ c.readable a

def TerminationClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.returnPC ∧
    ∀ t, Run c p s t → t = final

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List Peer), slots.length = (fullTrace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c p s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c p s (fullTrace c p s) slots final ∧ final.regs.get? .PC = some c.returnPC ∧
      final.regs.get? .x10 = some (status (c.change p s)) ∧ ResultWord c p s final


def Public (c : Call) (p q : Mapping) (s t : Machine) : Prop :=
  (c.request p s).event.connection = (c.request q t).event.connection ∧
    (c.request p s).event.count = (c.request q t).event.count ∧
    ∀ index < c.geometry.count, ∀ field, field = 0 ∨ field = inflightField →
      c.wordsAt p s (c.geometry.start + index * Conn.stride + field) =
        c.wordsAt q t (c.geometry.start + index * Conn.stride + field)

def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t → Public c p q s t →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧ fullTrace c p s = fullTrace c q t

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some (status (c.change p s)) ∧
    Stable p s final ∧ Written c p s final ∧ ResultWord c p s final

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI)
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SUB)
  | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BLTU) | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop :=
  sites.all (fun site => timingSafe site.scalar) = true ∧
  Conn.RISCV64.sites.all (fun site => Conn.RISCV64.timingSafe site.scalar) = true ∧
  Slot.RISCV64.sites.all (fun site => Slot.RISCV64.timingSafe site.scalar) = true ∧
  AcrossEntries fun c p s => ∃ final, Run c p s final ∧
    (fullTrace c p s).length = 7 + (Conn.RISCV64.trace c.lookup p s).length +
      (match c.change p s with
        | none => 6
        | some update =>
          if (c.request p s).event.count.toNat < (c.wordsAt p s update.address).toNat then 15 else 16)

def EffectsClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map (UInt8.ofNat ∘ BitVec.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.OnSent.RISCV64
