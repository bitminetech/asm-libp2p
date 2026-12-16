import Models.OnStreamWriteRISCV64Contract

noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

def Safe (c : Call) : Prop :=
  Permitted c (initial c) ∧ Permitted c (selectPath c) ∧ Permitted c (epilogue c) ∧
  (Active c.q ∧ Fits c.q → Permitted c (queuePath c) ∧ Permitted c [event c.base 28] ∧
    StreamQueue.RISCV64.Safe c.enqueue) ∧
  (Reject c.q → Permitted c (abortPath c) ∧ StreamAbort.RISCV64.Safe c.abort)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .BTYPE (_,_,_,.BLTU) => true
  | _ => AppStream.RISCV64.timingSafe i

def lookupTrace (c : Call) (p : Mapping) (x : Machine) : List Observation :=
  (AppStream.RISCV64.trace c.lookup p x).map fun e =>
    let o := e.exposed c.lookup
    ⟨o.pc,o.granules,o.data⟩

open scoped Classical in
def events (c : Call) (p : Mapping) (x : Machine) :=
  initial c ++ lookupTrace c p x ++ selectPath c ++
    (if Active c.q ∧ Fits c.q then queuePath c ++ StreamQueue.RISCV64.events c.enqueue ++ [event c.base 28] else []) ++
    (if Reject c.q then abortPath c ++ StreamAbort.RISCV64.events c.abort else []) ++ epilogue c

def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y, SegmentAt c s (initial c) x ∧ AppStream.RISCV64.Entry c.lookup p x ∧
    AppStream.RISCV64.Run c.lookup p x y ∧ CheckMem c p s y ∧ t.mem = (result c p y).mem

def PublicTraceClaim : Prop := ∀ c p s t bytes, Boundary c p s →
  let d := {c with q := {c.q with queue := {c.q.queue with bytes := bytes}}}
  Boundary d p t → c.q.queue.count = bytes.length →
  ∃ a b x y, Run c p s a ∧ Run d p t b ∧ SegmentAt c s (initial c) x ∧
    SegmentAt d t (initial d) y ∧ events c p x = events d p y

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal AppStream.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamQueue.RISCV64.requirements ∧ Discv5.Baseline.Equal StreamAbort.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => (∀ x, SegmentAt c s (initial c) x →
    (events c p x).length ≤ 2800 + 6*c.q.queue.count + 942*c.q.abort.reset.nodes.length) ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    AppStream.RISCV64.requirements.timing ∧ StreamQueue.RISCV64.requirements.timing ∧
    StreamAbort.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamWrite.RISCV64
