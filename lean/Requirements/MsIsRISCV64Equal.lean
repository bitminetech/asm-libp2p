import Requirements.MsIsRISCV64

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000



abbrev Event := Sum (Fin 24) Copy.RISCV64.Event

def childTrace (c : Call) := publicTrace (callee c.base) c.job c.left c.right c.out c.job (compareDescriptor c)
def startSites : List (Fin 24) := [0,1,2,3,4,5]
def bodySites : List (Fin 24) := [6,7,8,9,10,11,12,13,14,15,16,17,18,19]
def endSites : List (Fin 24) := [20,21,22,23]

def trace (c : Call) : List Event :=
  startSites.map Sum.inl ++
  (if c.count.toNat ≤ maximumComparedBytes then
    bodySites.map Sum.inl ++ (childTrace c).map Sum.inr else []) ++ endSites.map Sum.inl

inductive Run (c : Call) (p : Placement) : List Event → Machine → Machine → Prop where
  | done {s : Machine} (pc : s.regs.get? .PC = some c.returnPC) : Run c p [] s s
  | step {s t u : Machine} {i : Fin 24} {tail : List Event} (away : sitePC c.base i ≠ c.returnPC)
      (retired : fetchedStep c.base i s t) (observation : observed c i s = wrapperEvent c i)
      (rest : Run c p tail t u) : Run c p (.inl i :: tail) s u
  | nested {s t u : Machine} {events : List Copy.RISCV64.Event} {tail : List Event}
      (call : ByteComparison.RISCV64.Observed p (callee c.base) c.job c.left c.right c.out
        (resume c.base) events s t)
      (rest : Run c p tail t u) : Run c p (events.map Sum.inr ++ tail) s u

inductive Scheduled (c : Call) (p : Placement) : List (List Peer) → List Event → Machine → Machine → Prop where
  | done {s : Machine} (g : List Peer) (pc : (applyPeerWrites s g).regs.get? .PC = some c.returnPC) :
      Scheduled c p [g] [] s (applyPeerWrites s g)
  | step {s t u : Machine} {i : Fin 24} {tail : List Event} {g : List Peer} {gs : List (List Peer)}
      (away : sitePC c.base i ≠ c.returnPC)
      (retired : fetchedStep c.base i (applyPeerWrites s g) t)
      (observation : observed c i (applyPeerWrites s g) = wrapperEvent c i)
      (rest : Scheduled c p gs tail t u) : Scheduled c p (g::gs) (.inl i :: tail) s u
  | nested {s t u : Machine} {events : List Copy.RISCV64.Event} {tail : List Event} {groups gs : List (List Peer)}
      (call : ByteComparison.RISCV64.Scheduled p (callee c.base) (resume c.base)
        (groups ++ [[]]) events s t)
      (rest : Scheduled c p gs tail t u) :
      Scheduled c p (groups ++ gs) (events.map Sum.inr ++ tail) s u

def Granted (c : Call) : Event → Prop
  | .inl i => Span c.text (sitePC c.base i) 4 ∧
      ∀ w a n, (wrapperEvent c i).data = some (w,a,n) →
        ∃ r ∈ (if w then [c.frame,c.outputRegion] else c.frame :: c.inputs), Span r a n
  | .inr ev => ByteComparison.RISCV64.CodeWithin (callee c.base) ev.1 ∧
      ∀ a ∈ ev.2, ByteComparison.RISCV64.Within (c.frame :: c.inputs) [c.frame,c.outputRegion] a

def Frame (c : Call) (p : Placement) (s t : Machine) : Prop :=
  ∀ a, ¬ByteComparison.RISCV64.Backed p [c.frame,c.outputRegion] a → t.mem[a.toNat]? = s.mem[a.toNat]?

def ABI (c : Call) (p : Placement) (s t : Machine) : Prop :=
  Stable p s t ∧ t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
    t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some (0#64)

def Result (c : Call) (p : Placement) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some (0#64) ∧ mappedBytes (p.view t) c.out 8 = result p c s

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c p (trace c) s t ∧ Result c p s t
def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c p (trace c) s t ∧ ABI c p s t
def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c p (trace c) s t ∧ Frame c p s t ∧ ∀ ev ∈ trace c, Granted c ev
def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c p (trace c) s t ∧ t.regs.get? .PC = some c.returnPC ∧ (trace c).length ≤ 1209
def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ gs : List (List Peer), gs.length = (trace c).length + 1 →
    (∀ w ∈ gs.flatten, PeerSafe c p w.1) →
    ∃ t, Run c p (trace c) s t ∧ ABI c p s t ∧ Result c p s t ∧
      Scheduled c p gs (trace c) s (applyPeerWrites t gs.flatten)
def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ a b, Run c p (trace c) s a ∧ Run c p (trace c) t b
def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c p (trace c) s t ∧ Result c p s t ∧ Frame c p s t ∧ Stable p s t
def TimingClaim : Prop :=
  sites.all (fun i => ByteEquality.RISCV64.timingSafe i.scalar) = true ∧
  ByteComparison.RISCV64.sites.all (fun i => ByteEquality.RISCV64.timingSafe i.scalar) = true ∧
  ByteEquality.RISCV64.sites.all (fun i => ByteEquality.RISCV64.timingSafe i.scalar) = true ∧
  TerminationClaim
def EffectsClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c p (trace c) s t ∧ ABI c p s t ∧ Frame c p s t

def requirements : Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.MsIs.RISCV64
