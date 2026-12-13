import Requirements.DecayRISCV64

noncomputable section
namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord)

structure Single (c : Call) (site : Site) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (addressAt c.base site.offset)
  inside : s.regs.get? .PC ≠ some c.back
  fetched : (fetch ()).run s = .ok (fetchedEncoding site.encoding) s
  decoded : site.encoding.decode.run s = .ok site.instr s
  retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t

structure PeerSafe (c : Call) (p : Placement) (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ i < executableExtent, p.physical (addressAt c.base i) ≠ peer
  buffers : ∀ arg ∈ c.buffers, ∀ i < 8, p.physical (addressAt arg i) ≠ peer
  returnCode : ∀ i < 2, p.physical (addressAt c.back i) ≠ peer

structure Observation where
  pc : Address
  granules : List (Address × Nat)
  data : Option (Bool × Address × Nat)

def publicData (c : Call) (offset : Nat) : Option (Bool × Address × Nat) :=
  if offset = 0 then some (false, c.counter, 8)
  else if offset = 4 then some (false, c.factor, 8)
  else if offset = 8 then some (false, c.threshold, 8)
  else if offset = 550 then some (true, c.counter, 8)
  else none

def publicObservation (c : Call) (site : Site) : Observation :=
  let address := addressAt c.base site.offset
  let encoding : VarintLength.RISCV64.Encoding := match site.encoding with
    | .compressed word => .compressed word
    | .base word => .base word
  ⟨address, VarintLength.RISCV64.granulesAt address encoding, publicData c site.offset⟩

def observedData (s : Machine) : instruction → Option (Bool × Address × Nat)
  | .LOAD (_, src, _, _, bytes) => (projectReg s src).map fun a => (false, a, bytes.toNat)
  | .STORE (_, _, dst, bytes) => (projectReg s dst).map fun a => (true, a, bytes.toNat)
  | _ => none

def observed (c : Call) (site : Site) (s : Machine) : Observation :=
  { (publicObservation c site) with data := observedData s site.scalar }

def observations (c : Call) (path : List Nat) : List Observation :=
  path.filterMap fun offset =>
    (sites.find? fun site => site.offset == offset).map (publicObservation c)

def afterLoads (a b threshold : Word) : ScalarState :=
  (({ regs := fun _ => 0, readWord := fun _ => 0 } : ScalarState).write (.Regidx 5) a
    |>.write (.Regidx 6) b).write (.Regidx 12) threshold

def loaded (c : Call) (p : Placement) (s : Machine) : ScalarState :=
  afterLoads (mappedBytes (p.view s) c.counter 8) (mappedBytes (p.view s) c.factor 8)
    (mappedBytes (p.view s) c.threshold 8)

def callTrace (c : Call) (p : Placement) (s : Machine) : List Observation :=
  let middle := (runUntil sites 546 123 10 (loaded c p s)).map Prod.fst
  observations c ([0, 4, 8] ++ middle.getD [] ++ [546, 550, 554, 556])

structure ObservedStep (c : Call) (event : Observation) (s t : Machine) : Prop where
  linked : ∃ site ∈ sites, Single c site s t ∧ event = observed c site s

inductive Interleaves (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Interleaves c p s [] s
  | cpu {s t final : Machine} {event : Observation} {events : List Observation}
      (step : ObservedStep c event s t) (rest : Interleaves c p t events final) :
      Interleaves c p s (event :: events) final
  | peer {s final : Machine} {events : List Observation} (address : Address) (byte : BitVec 8)
      (allowed : PeerSafe c p address) (rest : Interleaves c p (patchByte s address byte) events final) :
      Interleaves c p s events final

inductive Serial (c : Call) : Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Serial c s [] s
  | next {s t final : Machine} {event : Observation} {events : List Observation}
      (step : ObservedStep c event s t) (rest : Serial c t events final) :
      Serial c s (event :: events) final

def Run (c : Call) (p : Placement) (s final : Machine) : Prop := Serial c s (callTrace c p s) final

def referenceMemory (c : Call) (p : Placement) (s : Machine) :=
  (patchWord s (p.physical c.counter) (reference c p s).1).mem

def outputBytes (c : Call) (p : Placement) (s final : Machine) : Prop :=
  ∀ i < 8, (p.view final).byteAt (addressAt c.counter i) =
    (((reference c p s).1 >>> (8 * i)).setWidth 8)

def accrued (c : Call) (p : Placement) (s final : Machine) : Prop :=
  ∃ control status, s.regs.get? .fcsr = some control ∧ s.regs.get? .mstatus = some status ∧
    let flags := _get_Fcsr_FFLAGS control ||| raisedFlags (reference c p s).2
    final.regs.get? .fcsr = some (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)) 4 0 flags) ∧
    final.regs.get? .mstatus = some (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1)

def ReferenceClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  final.regs.get? .x10 = some 0 ∧ final.mem = referenceMemory c p s ∧ outputBytes c p s final

def ABIClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  final.regs.get? .PC = some c.back ∧ final.regs.get? .x10 = some 0 ∧
  ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def DataAllowed (c : Call) (event : Observation) : Prop :=
  ∀ writes address size, event.data = some (writes, address, size) →
    size = 8 ∧ address ∈ c.buffers ∧ (writes = true → address = c.counter)

def MemoryClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  final.mem = referenceMemory c p s ∧ RAMFrame p.ordinary s final ∧
  ∀ event ∈ callTrace c p s, DataAllowed c event

def TerminationClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  final.regs.get? .PC = some c.back ∧
  (∀ other, Run c p s other → other = final) ∧
  (∀ event ∈ callTrace c p s, event.pc ≠ c.back) ∧ (callTrace c p s).length ≤ 130

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ slots : List (List (Address × BitVec 8)), slots.length = (callTrace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ final, Interleaves c p s (callTrace c p s) final ∧ outputBytes c p s final ∧
      final.regs.get? .PC = some c.back ∧ final.regs.get? .x10 = some 0 ∧ accrued c p s final

def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t →
  mappedBytes (p.view s) c.counter 8 = mappedBytes (q.view t) c.counter 8 →
  mappedBytes (p.view s) c.factor 8 = mappedBytes (q.view t) c.factor 8 →
  mappedBytes (p.view s) c.threshold 8 = mappedBytes (q.view t) c.threshold 8 →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧ callTrace c p s = callTrace c q t

def DisclosureClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  final.mem = referenceMemory c p s ∧ final.regs.get? .x10 = some 0 ∧ accrued c p s final ∧
  final.sailOutput = s.sailOutput

def TimingClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  (callTrace c p s).length =
    ((runUntil sites 546 123 10 (loaded c p s)).map (fun result => result.1.length)).getD 0 + 7

def EffectsClaim : Prop := ∀ c p s, Entry c p s → ∃ final, Run c p s final ∧
  Stable p s final ∧ accrued c p s final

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

end Libp2p.Decay.RISCV64
