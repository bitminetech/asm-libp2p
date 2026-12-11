import Models.CopyRISCV64
import Models.Copy
import Models.RISCV64Placement
import Proofs.VarintPutRISCV64RAM

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchByte)

structure UserRAM (s : Machine) : Prop where
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translation : ∃ mode, (translationMode .User).run s = .ok mode s

abbrev Word := BitVec 64

inductive GPR where
  | count | destOffset | sourceOffset | descriptor | source | dest | mode | scratch | value
  deriving DecidableEq

def GPR.index : GPR → BitVec 5
  | .count => 5
  | .destOffset => 6
  | .sourceOffset => 7
  | .descriptor => 10
  | .source => 11
  | .dest => 12
  | .mode => 28
  | .scratch => 29
  | .value => 30

def GPR.reg : GPR → Register
  | .count => .x5
  | .destOffset => .x6
  | .sourceOffset => .x7
  | .descriptor => .x10
  | .source => .x11
  | .dest => .x12
  | .mode => .x28
  | .scratch => .x29
  | .value => .x30

def GPR.cast (r : GPR) : Word → RegisterType r.reg := by
  cases r <;> exact id

def GPR.get (r : GPR) (s : Machine) : Option Word :=
  match r with
  | .count => s.regs.get? .x5
  | .destOffset => s.regs.get? .x6
  | .sourceOffset => s.regs.get? .x7
  | .descriptor => s.regs.get? .x10
  | .source => s.regs.get? .x11
  | .dest => s.regs.get? .x12
  | .mode => s.regs.get? .x28
  | .scratch => s.regs.get? .x29
  | .value => s.regs.get? .x30

inductive FirstReturn (base target : Address) : List Index → Machine → Machine → Prop where
  | stop {s : Machine} (returned : s.regs.get? .PC = some target) : FirstReturn base target [] s s
  | step {i : Index} {tail : List Index} {s t u : Machine}
      (outside : sitePC base i ≠ target) (fetch : Fetched base i s t)
      (rest : FirstReturn base target tail t u) : FirstReturn base target (i :: tail) s u

structure DataAccess where
  address : Address
  width : Nat
  write : Bool
  deriving DecidableEq

abbrev Event := Address × List DataAccess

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
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x28 | .x29 | .x30 => true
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

abbrev Peer := Address × BitVec 8

def applyPeer (s : Machine) (peer : Peer) : Machine := patchByte s peer.1 peer.2

structure PeerSafe (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ a, (⟨base, executableExtent⟩ : Region).Contains a → p.physical a ≠ peer
  readable : ∀ r ∈ inputs, ∀ a, r.Contains a → p.physical a ≠ peer
  writable : ∀ a, output.Contains a → p.physical a ≠ peer

def applyPeers (s : Machine) (peers : List Peer) : Machine := peers.foldl applyPeer s

def SafeBatch (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peers : List Peer) : Prop := ∀ peer ∈ peers, PeerSafe p base inputs output peer.1

def descriptorWord (p : Placement) (s : Machine) (job : Address) (offset : BitVec 12) : Word :=
  extend_value false (mappedBytes (p.view s) (job + sign_extend (m := 64) offset) 8)

def descriptorAccess (job : Address) (offset : BitVec 12) : DataAccess :=
  ⟨job + sign_extend (m := 64) offset, 8, false⟩

def destinationCheckTrace (extent offset : Word) : List Index :=
  if extent.toNat < offset.toNat then [3] else [3, 4, 5]

def sourceCheckTrace (extent offset : Word) : List Index :=
  if extent.toNat < offset.toNat then [18] else [18, 19, 20]

def overlapTrace (srcOffset dstOffset : Word) : List Index :=
  if dstOffset.toNat ≤ srcOffset.toNat then [13] else [13, 14, 15]

def alignmentMask (src dst : Word) : Word := (src ||| dst) &&& 7

def readCopyJob (p : Placement) (s : Machine) (job : Address) : WordJob :=
  ⟨descriptorWord p s job 0, descriptorWord p s job 8, descriptorWord p s job 16,
    descriptorWord p s job 24, descriptorWord p s job 32, descriptorWord p s job 40⟩

def validationTrace (job : WordJob) : List Index :=
  let destination := [0, 1, 2] ++ destinationCheckTrace job.stateExtent job.destinationOffset
  if !machineRoom job.destinationOffset job.count job.stateExtent then destination
  else
    let mode := destination ++ [6, 7, 8, 9]
    if job.mode = 0 then mode ++ sourceCheckTrace job.sourceExtent job.sourceOffset ++
      (if machineRoom job.sourceOffset job.count job.sourceExtent then [21, 22] else [])
    else if job.mode ≠ 1 then mode ++ [10, 11]
    else if job.sourceExtent ≠ 0 then mode ++ [10, 11, 12]
    else
      let overlap := mode ++ [10, 11, 12] ++ overlapTrace job.sourceOffset job.destinationOffset
      if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then overlap
      else overlap ++ [16, 17] ++ sourceCheckTrace job.stateExtent job.sourceOffset ++
        (if machineRoom job.sourceOffset job.count job.stateExtent then [21, 22] else [])

def validationAccess (job : WordJob) (arg : Address) : List DataAccess :=
  (([40, 32, 16] : List (BitVec 12)) ++
    if !machineRoom job.destinationOffset job.count job.stateExtent then []
    else [24, 8, 0] ++
      if job.mode = 0 then []
      else if job.mode ≠ 1 then []
      else if job.sourceExtent ≠ 0 then []
      else if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then []
      else [16]).map (descriptorAccess arg)

def byteBody : List Index := [34, 35, 36, 37, 38, 39, 40]

def copyAccesses (width : Nat) : Nat → Address → Address → List DataAccess
  | 0, _, _ => []
  | n + 1, src, dst => ⟨src, width, false⟩ :: ⟨dst, width, true⟩ ::
    copyAccesses width n (src + BitVec.ofNat 64 width) (dst + BitVec.ofNat 64 width)

def wordBody : List Index := [27, 28, 29, 30, 31, 32, 33]

def wide (src dst : Word) : Bool := decide (alignmentMask src dst = 0)

def fullPayloadTrace (src dst count : Word) : List Index :=
  let words := wideCount (wide src dst) count.toNat
  [23, 24, 25] ++
    (if wide src dst then [26] ++ (List.replicate words wordBody).flatten ++ [27] else []) ++
    (List.replicate (count.toNat - 8 * words) byteBody).flatten ++ [34]

def fullPayloadAccess (src dst count : Word) : List DataAccess :=
  let words := wideCount (wide src dst) count.toNat
  copyAccesses 8 words src dst ++
    copyAccesses 1 (count.toNat - 8 * words) (src + BitVec.ofNat 64 (8 * words))
      (dst + BitVec.ofNat 64 (8 * words))

def callTracePlan (job : WordJob) (plan : Nat × Option (Word × Word × Word)) : List Index :=
  validationTrace job ++ match plan.2 with
  | some (source, destination, count) => fullPayloadTrace source destination count ++ [41, 42]
  | none => if plan.1 = 1 then [43, 44] else [45, 46]

def callTrace (job : WordJob) (src dst : Word) : List Index :=
  callTracePlan job (wordPlan job src dst)

def callAccessPlan (job : WordJob) (arg : Address) (plan : Nat × Option (Word × Word × Word)) :
    List DataAccess :=
  validationAccess job arg ++ match plan.2 with
  | some (source, destination, count) => fullPayloadAccess source destination count
  | none => []

def callAccess (job : WordJob) (arg : Address) (src dst : Word) : List DataAccess :=
  callAccessPlan job arg (wordPlan job src dst)

def memoryView (p : Placement) (t : Machine) : Memory := fun a =>
  if a < 2^64 then UInt8.ofBitVec ((p.view t).byteAt (BitVec.ofNat 64 a)) else 0

def IsolatedWrites (p : Placement) (output : Region) : Prop :=
  ∀ a b, output.Contains a → p.physical a = p.physical b → a = b

def AccessWithin (inputs : List Region) (output : Region) (access : DataAccess) : Prop :=
  if access.write then Span output access.address access.width
  else ∃ r ∈ inputs, Span r access.address access.width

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

def peerView (p : Placement) (before : Memory) (peer : Peer) : Memory := fun a =>
  if a < 2^64 ∧ p.physical (BitVec.ofNat 64 a) = peer.1 then UInt8.ofBitVec peer.2 else before a

def applyPeerView (p : Placement) (initial : Memory) (peers : List Peer) : Memory :=
  peers.foldl (peerView p) initial

end Libp2p.Copy.RISCV64
