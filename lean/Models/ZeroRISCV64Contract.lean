import Models.ZeroRISCV64
import Models.Zero
import Models.CopyRISCV64Contract
import Proofs.CopyRISCV64Registers

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (DataAccess Event UserRAM Word GPR applyPeers)
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchByte patchWord)

inductive FirstReturn (base target : Address) : List Index → Machine → Machine → Prop where
  | stop {s : Machine} (returned : s.regs.get? .PC = some target) : FirstReturn base target [] s s
  | step {i : Index} {tail : List Index} {s t u : Machine}
      (outside : sitePC base i ≠ target) (fetch : Fetched base i s t)
      (rest : FirstReturn base target tail t u) : FirstReturn base target (i :: tail) s u

/-- Observations project the effective address and width from the actual expanded Sail instruction.
The execution theorems establish that each data operation uses ordinary unmasked RAM. -/
def accessAt (s : Machine) (i : Index) : List DataAccess :=
  match (siteAt i).scalar with
  | .LOAD (offset, reg, _, _, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, false⟩]
    | .error _ _ => []
  | .STORE (offset, _, reg, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, true⟩]
    | .error _ _ => []
  | _ => []

def observation (base : Address) (i : Index) (s : Machine) : Event :=
  (sitePC base i, accessAt s i)

inductive Observed (base : Address) : List Index → List Event → Machine → Machine → Prop where
  | done (s : Machine) : Observed base [] [] s s
  | step {i : Index} {trail : List Index} {events : List Event} {s t u : Machine} :
      Fetched base i s t → Observed base trail events t u →
      Observed base (i :: trail) (observation base i s :: events) s u

def RunAccess (base : Address) (sites : List Index) (accesses : List DataAccess) (s t : Machine) : Prop :=
  ∃ events, Observed base sites events s t ∧ events.flatMap Prod.snd = accesses

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x11 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

/-- Only physical backing of the output may change. -/
def OutputBacking (p : Placement) (output : Region) (physical : Address) : Prop :=
  ∃ a, output.Contains a ∧ p.physical a = physical

structure Frame (p : Placement) (output : Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ physical, ¬OutputBacking p output physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

/-- OS mapping grants remain valid for any state preserving architectural
    configuration and page-table metadata. This excludes intermediate-state
    assumptions about the value produced by a particular instruction. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (inputs : List Region) (output : Region) : Prop where
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a n, (n = 1 ∨ n = 8) →
    (∃ r ∈ inputs, Span r a n) → (n = 8 → a.toNat % 8 = 0) →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a n, (∃ r ∈ inputs, Span r a n) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → UserRAM t
  write : ∀ t, Stable p initial t → ∀ a, Span output a 8 →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p initial t → ∀ a, output.Contains a → OrdinaryByteWrite t a (p.physical a)
  contiguousOutput : ∀ a, Span output a 8 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)
  distinctOutput : ∀ a b, output.Contains a → output.Contains b →
    p.physical a = p.physical b → a = b

structure InvocationCode (p : Placement) (base : Address) (initial : Machine) : Prop where
  valid : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (p.view initial) base
  even : base.toNat % 2 = 0

abbrev Peer := Libp2p.Copy.RISCV64.Peer

structure PeerSafe (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ a, (⟨base, executableExtent⟩ : Region).Contains a → p.physical a ≠ peer
  readable : ∀ r ∈ inputs, ∀ a, r.Contains a → p.physical a ≠ peer
  writable : ∀ a, output.Contains a → p.physical a ≠ peer

def SafeBatch (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peers : List Peer) : Prop := ∀ peer ∈ peers, PeerSafe p base inputs output peer.1

def staged (base : Address) (i : Index) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base i)

def linearState (base : Address) (i : Index) (dst : GPR) (v : Word) (s : Machine) : Machine :=
  put (dst.set (staged base i s) v) .PC (sequentialTarget base i)

def branchState (base : Address) (i target : Index) (s : Machine) : Machine :=
  put (put (staged base i s) .nextPC (sitePC base target)) .PC (sitePC base target)

def DescriptorReads (inputs : List Region) (job : Address) : Prop :=
  ∀ offset : BitVec 12, offset ∈ [0, 8, 16] →
    let a := job + sign_extend (m := 64) offset
    (∃ r ∈ inputs, Span r a 8) ∧ a.toNat % 8 = 0

def descriptorWord (p : Placement) (s : Machine) (job : Address) (offset : BitVec 12) : Word :=
  extend_value false (mappedBytes (p.view s) (job + sign_extend (m := 64) offset) 8)

def descriptorAccess (job : Address) (offset : BitVec 12) : DataAccess :=
  ⟨job + sign_extend (m := 64) offset, 8, false⟩

def readJob (p : Placement) (s : Machine) (job : Address) : WordJob :=
  ⟨descriptorWord p s job 0, descriptorWord p s job 8, descriptorWord p s job 16⟩

def validationTrace (j : WordJob) : List Index :=
  [0, 1, 2] ++ if j.extent.toNat < j.offset.toNat then [] else [3, 4, 5]

def validationAccess (j : WordJob) (job : Address) : List DataAccess :=
  ([0, 8] ++ if j.extent.toNat < j.offset.toNat then [] else [16]).map (descriptorAccess job)

def width (wide : Bool) : Nat := if wide then 8 else 1

def head (wide : Bool) : Index := if wide then 10 else 15

def iteration (wide : Bool) : List Index :=
  if wide then [10, 11, 12, 13, 14] else [15, 16, 17, 18, 19]

def storeState (p : Placement) (base dst : Address) (wide : Bool) (s : Machine) : Machine :=
  if wide then
    put (patchWord (staged base 11 s) (p.physical dst) 0) .PC (sequentialTarget base 11)
  else
    put (patchByte (staged base 16 s) (p.physical dst) 0) .PC (sequentialTarget base 16)

def storeMem (p : Placement) (wide : Bool) (dst : Address) (s : Machine) : Machine :=
  if wide then patchWord s (p.physical dst) 0 else patchByte s (p.physical dst) 0

def writes (wide : Bool) : Nat → Address → List DataAccess
  | 0, _ => []
  | n + 1, dst => ⟨dst, width wide, true⟩ ::
      writes wide n (dst + BitVec.ofNat 64 (width wide))

def storeMany (p : Placement) (wide : Bool) : Nat → Address → Machine → Machine
  | 0, _, s => s
  | n + 1, dst, s =>
    storeMany p wide n (dst + BitVec.ofNat 64 (width wide)) (storeMem p wide dst s)

def Writable (wide : Bool) (output : Region) (dst : Address) (n : Nat) : Prop :=
  ∀ k < n, let p := dst + BitVec.ofNat 64 (width wide * k)
    Span output p (width wide) ∧ (wide = true → p.toNat % 8 = 0)

def wide (offset : Word) : Bool := decide (offset &&& 7#64 = 0#64)

def dispatchSites (offset : Word) : List Index :=
  [6, 7, 8] ++ if wide offset then [9] else []

def payloadSites (useWords : Bool) (n : Nat) : List Index :=
  let words := if useWords then n / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if useWords then [10] else []) ++
    (List.replicate (n - words * 8) (iteration false)).flatten ++ [15]

def payloadWrites (useWords : Bool) (n : Nat) (dst : Address) : List DataAccess :=
  let words := if useWords then n / 8 else 0
  writes true words dst ++ writes false (n - words * 8) (dst + BitVec.ofNat 64 (8 * words))

def payloadMem (p : Placement) (useWords : Bool) (n : Nat) (dst : Address) (t : Machine) : Machine :=
  let words := if useWords then n / 8 else 0
  storeMany p false (n - words * 8) (dst + BitVec.ofNat 64 (8 * words)) (storeMany p true words dst t)

def callSites (j : WordJob) : List Index :=
  validationTrace j ++ if valid j then dispatchSites j.offset ++ payloadSites (wide j.offset) j.count.toNat ++ [20,21]
    else [22,23]

def callAccess (j : WordJob) (job dst : Address) : List DataAccess :=
  validationAccess j job ++ if valid j then payloadWrites (wide j.offset) j.count.toNat (dst + j.offset) else []

def resultMemory (p : Placement) (s : Machine) (dst : Address) (j : WordJob) : Machine :=
  if valid j then payloadMem p (wide j.offset) j.count.toNat (dst + j.offset) s else s

inductive Scheduled (base target : Address) :
    List (List Peer) → List Index → List Event → Machine → Machine → Prop where
  | done {s : Machine} (group : List Peer) :
    (applyPeers s group).regs.get? .PC = some target →
    Scheduled base target [group] [] [] s (applyPeers s group)
  | step {i : Index} {indices : List Index} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer} {groups : List (List Peer)} :
    sitePC base i ≠ target → Fetched base i (applyPeers s group) t →
    observation base i (applyPeers s group) = event →
    Scheduled base target groups indices events t u →
    Scheduled base target (group :: groups) (i :: indices) (event :: events) s u

end Libp2p.Zero.RISCV64
