import Requirements.OutDropRISCV64

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites)
open Copy.RISCV64 (DataAccess)

def Run (c : Call) (s t : Machine) (events : List Event) : Prop :=
  Retires c events s t ∧ Trace c events

def bytes (c : Call) (p : Placement) (s : Machine) : Bytes := fun i =>
  UInt8.ofBitVec ((p.view s).byteAt (c.payload + BitVec.ofNat 64 i))

def Result (c : Call) (p : Placement) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some (BitVec.ofNat 64 (status c.length c.count)) ∧
  mappedBytes (p.view t) c.state 8 = BitVec.ofNat 64 (remaining c.length c.count) ∧
  ∀ i < capacity, bytes c p t i = payload (bytes c p s) c.length c.count i

def StateWrite (c : Call) (a : Address) : Prop :=
  accepts c.length c.count ∧
    ((⟨c.state, 8⟩ : Region).Contains a ∨
      (⟨c.payload, c.length - c.count⟩ : Region).Contains a)

def Authorized (c : Call) (a : Address) (write : Bool) : Prop :=
  c.frame.Contains a ∨
    if write then StateWrite c a else c.argument.Contains a ∨ c.buffer.Contains a

def PeerSafe (c : Call) (p : Placement) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ r ∈ c.regions, ∀ v, r.Contains v → a ≠ p.physical v

def ABI (c : Call) (p : Placement) (s t : Machine) : Prop :=
  t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
  t.regs.get? .x2 = some c.stack ∧ Stable p s t

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧ Result c p s t ∧
    (accepts c.length c.count →
      sequence (bytes c p t) (remaining c.length c.count) =
        (sequence (bytes c p s) c.length).drop c.count)

def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧ ABI c p s t

def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧
    (∀ event ∈ events, ∀ a n, (a,n) ∈ event.fetch → Span c.text a n ∨ Span c.copyText a n) ∧
    (∀ event ∈ events, ∀ access ∈ event.data, ∀ i < access.width,
      Authorized c (access.address + BitVec.ofNat 64 i) access.write) ∧
    (∀ a, (∀ v, c.frame.Contains v ∨ StateWrite c v → a ≠ p.physical v) →
      t.mem[a.toNat]? = s.mem[a.toNat]?)

def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧ t.regs.get? .PC = some c.returnPC ∧
    (∀ event ∈ events, event.pc ≠ c.returnPC) ∧
    (∀ other observations, Run c s other observations → other = t)

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ slots : List (List Peer), slots.length = c.prefix.length + c.middle.length + c.suffix.length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ t events, Run c s t events ∧ Result c p s t ∧
      Interleaves c events slots s (applyPeerWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ sf tf e f, Run c s sf e ∧ Run c t tf f ∧
    e.map (fun o => (o.pc, o.fetch)) = f.map (fun o => (o.pc, o.fetch)) ∧
    e.flatMap Event.data = f.flatMap Event.data

def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧ Result c p s t ∧ Stable p s t

def TimingClaim : Prop := sites.all (fun s => Copy.RISCV64.timingSafe s.scalar) = true ∧
  Copy.RISCV64.sites.all (fun s => Copy.RISCV64.timingSafe s.scalar) = true ∧
  ∀ c p s, Entry c p s → ∃ t events, Run c s t events ∧
    events.length ≤ 59 + 7 * (c.length - c.count)

def EffectsClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t events, Run c s t events ∧ ABI c p s t ∧
    (∀ a, (∀ v, c.frame.Contains v ∨ StateWrite c v → a ≠ p.physical v) →
      t.mem[a.toNat]? = s.mem[a.toNat]?)

def requirements : Discv5.Baseline.Requirements where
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

end Libp2p.OutDrop.RISCV64
