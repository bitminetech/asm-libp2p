import Models.CopyARM64Trace
import Models.VarintLengthARM64

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)

def Separated (base address : Word) (size : Nat) : Prop :=
  ∀ site : Site, ∀ i : Fin 4, ∀ j < size,
    sitePC base site + BitVec.ofNat 64 i.val ≠ address + BitVec.ofNat 64 j

def passWidth (wide : Bool) : Nat := if wide then 8 else 1

def passSite (wide : Bool) : Site := if wide then 29 else 35

def passMemory (wide : Bool) (m : Arm64.Memory) (source destination : Word) : Arm64.Memory :=
  if wide then m.write64 destination (m.read64 source)
  else m.write8 destination (m.read8 source)

def passEvents (wide : Bool) (base source destination : Word) : List Event :=
  if wide then
    [(sitePC base 29, []), (sitePC base 30, []), (sitePC base 31, [⟨source, 8, false⟩]),
     (sitePC base 32, [⟨destination, 8, true⟩]), (sitePC base 33, []), (sitePC base 34, [])]
  else
    [(sitePC base 35, []), (sitePC base 36, [⟨source, 1, false⟩]),
     (sitePC base 37, [⟨destination, 1, true⟩]), (sitePC base 38, []), (sitePC base 39, [])]

def passesMemory (wide : Bool) : Nat → Arm64.Memory → Word → Word → Arm64.Memory
  | 0, m, _, _ => m
  | n + 1, m, source, destination =>
      let width := BitVec.ofNat 64 (passWidth wide)
      passesMemory wide n (passMemory wide m source destination) (source + width) (destination + width)

def passesEvents (wide : Bool) (base : Word) : Nat → Word → Word → List Event
  | 0, _, _ => []
  | n + 1, source, destination =>
      let width := BitVec.ofNat 64 (passWidth wide)
      passEvents wide base source destination ++ passesEvents wide base n (source + width) (destination + width)

def CanPass (wide : Bool) (base source destination : Word) (m : Arm64.Memory) : Nat → Prop
  | 0 => True
  | n + 1 =>
      let width := passWidth wide
      m.canRead source width = true ∧ m.canWrite destination width = true ∧
      Separated base destination width ∧
      CanPass wide base (source + BitVec.ofNat 64 width) (destination + BitVec.ofNat 64 width)
        (passMemory wide m source destination) n

def mixedEvents (base src dst : Word) (count : Nat) : List Event :=
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  passesEvents true base words src dst ++ [(sitePC base 29, []), (sitePC base 30, [])] ++
    passesEvents false base (count % 8) (src + offset) (dst + offset) ++ [(sitePC base 35, [])]

def mixedMemory (m : Arm64.Memory) (src dst : Word) (count : Nat) : Arm64.Memory :=
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  passesMemory false (count % 8) (passesMemory true words m src dst) (src + offset) (dst + offset)

def byteView (m : Arm64.Memory) : Copy.Memory :=
  fun a => UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a))

def Shadow (m : Arm64.Memory) (pure : Copy.Memory) : Prop :=
  ∀ a < 2^64, byteView m a = pure a

structure Exit where
  statusSite : Site
  returnSite : Site
  code : Word
  deriving DecidableEq

def success : Exit := ⟨40, 41, 0⟩
def tooSmall : Exit := ⟨42, 43, 1⟩
def invalid : Exit := ⟨44, 45, 2⟩

def Rest (s : State) : State := ambient (s.setStatus .Running)

def Preserves (s t : State) : Prop :=
  Rest t = Rest s ∧ ∀ r : BitVec 5, 9 ≤ r.toNat →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def readableDescriptor (s : State) : Prop :=
  ∀ slot : Fin 6, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * slot.val)) 8 = true

def routeSites (mode sourceExtent destination source count : Word) : List Site :=
  if mode = 0 then [11]
  else if mode ≠ 1 then [11, 12, 13]
  else if sourceExtent ≠ 0 then [11, 12, 13, 14]
  else if destination.toNat ≤ source.toNat then [11, 12, 13, 14, 15, 16, 20, 21]
  else if destination.toNat - source.toNat < count.toNat then [11, 12, 13, 14, 15, 16, 17, 18, 19]
  else [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

abbrev modeInvalid (mode sourceExtent destination source count : Word) : Prop :=
  mode ≠ 0 ∧ (mode ≠ 1 ∨ sourceExtent ≠ 0 ∨
    (source.toNat < destination.toNat ∧ destination.toNat - source.toNat < count.toNat))

def descriptorWord (s : State) (offset : Word) : Word :=
  s.mem.read64 (s.readReg64 .x0 + offset)

def readJob (s : State) : WordJob :=
  ⟨descriptorWord s 0, descriptorWord s 8, descriptorWord s 16,
    descriptorWord s 24, descriptorWord s 32, descriptorWord s 40⟩

abbrev checkRange (offset count extent : Word) : Prop :=
  extent.toNat < offset.toNat ∨ extent.toNat - offset.toNat < count.toNat

def rangeLen (offset extent : Word) : Nat := if extent.toNat < offset.toNat then 2 else 5

def validationSites (job : WordJob) : List Site :=
  [0, 1, 2] ++
  ([3, 4, 5, 6, 7] : List Site).take (rangeLen job.destinationOffset job.stateExtent) ++
  if checkRange job.destinationOffset job.count job.stateExtent then []
  else
    [8, 9, 10] ++ routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count ++
    if modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count then []
    else
      let extent := if job.mode = 0 then job.sourceExtent else job.stateExtent
      ([22, 23, 24, 25, 26] : List Site).take (rangeLen job.sourceOffset extent) ++
      if checkRange job.sourceOffset job.count extent then [] else [27, 28]

def jobReadOffset (site : Site) : Option Word :=
  if site = 0 then some 40
  else if site = 1 then some 32
  else if site = 2 then some 16
  else if site = 8 then some 24
  else if site = 9 then some 8
  else if site = 10 then some 0
  else if site = 21 then some 16
  else none

def validationEvents (base job : Word) (descriptor : WordJob) : List Event :=
  (validationSites descriptor).map fun site =>
    (sitePC base site, (jobReadOffset site).toList.map fun offset => ⟨job + offset, 8, false⟩)

def planStatusSite (plan : Nat × Option (Word × Word × Word)) : Site :=
  if plan.1 = 2 then 44 else if plan.1 = 1 then 42 else 29

structure PayloadRights (base : Word) (mem : Arm64.Memory) (src dst count : Word) : Prop where
  sourceFit : src.toNat + count.toNat ≤ 2^64
  destinationFit : dst.toNat + count.toNat ≤ 2^64
  overlap : ForwardSafe src.toNat dst.toNat count.toNat
  words : ∀ i < count.toNat / 8,
    let offset := BitVec.ofNat 64 (8 * i)
    mem.canRead (src + offset) 8 = true ∧ mem.canWrite (dst + offset) 8 = true ∧
      Separated base (dst + offset) 8
  bytes : ∀ i < count.toNat % 8,
    let offset := BitVec.ofNat 64 (8 * (count.toNat / 8)) + BitVec.ofNat 64 i
    mem.canRead (src + offset) 1 = true ∧ mem.canWrite (dst + offset) 1 = true ∧
      Separated base (dst + offset) 1

def exitFor (status : Nat) : Exit :=
  if status = 2 then invalid else if status = 1 then tooSmall else success

def exitEvents (base : Word) (exit : Exit) : List Event :=
  [(sitePC base exit.statusSite, []), (sitePC base exit.returnSite, [])]

def outcomeEvents (base : Word) (plan : Nat × Option (Word × Word × Word)) : List Event :=
  (match plan.2 with
    | none => []
    | some (src, dst, count) => mixedEvents base src dst count.toNat) ++
  exitEvents base (exitFor plan.1)

def outcomeBytes (m : Arm64.Memory) (result : Option (Word × Word × Word)) : Copy.Memory :=
  match result with
  | none => byteView m
  | some (src, dst, count) => reference (byteView m) src.toNat dst.toNat count.toNat

abbrev Peer := Word × BitVec 8

def Spares (peer : Word) (event : Event) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ peer) ∧
    ∀ access ∈ event.2, disjoint peer access

/-- A schedule assigns a chronologically ordered group to every boundary,
including the boundary after return. Every CPU step still fetches from memory. -/
inductive Scheduled (base : Word) : List (List Peer) → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | cpu {s t final site slots events} (before : List Peer)
      (step : StepAt (program base) base site (applyStateWrites s before) t)
      (after : Scheduled base slots events t final) :
      Scheduled base (before :: slots)
        (((applyStateWrites s before).pc, accessAt (applyStateWrites s before) site) :: events) s final

def peerBytes (writes : List Peer) : List PeerWrite :=
  writes.map fun w => (w.1.toNat, UInt8.ofBitVec w.2)

def peerOutcomeBytes (m : Arm64.Memory) (writes : List Peer) :
    Option (Word × Word × Word) → Copy.Memory
  | none => applyWrites (peerBytes writes) (byteView m)
  | some (src, dst, count) =>
      reference (applyWrites (peerBytes writes) (byteView m)) src.toNat dst.toNat count.toNat

/-- These permissions are established for independently borrowed extents before
the descriptor is read. Matching extent words bind the descriptor to those loans. -/
structure BufferRights (base : Word) (s : State) (sourceExtent stateExtent : Nat) : Prop where
  sourceRead : ∀ a, Within (s.readReg64 .x1).toNat sourceExtent a →
    s.mem.canRead (BitVec.ofNat 64 a) 1 = true
  stateRead : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    s.mem.canRead (BitVec.ofNat 64 a) 1 = true
  stateWrite : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    s.mem.canWrite (BitVec.ofNat 64 a) 1 = true
  stateApart : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    Separated base (BitVec.ofNat 64 a) 1
  descriptorApart : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    ¬Within (s.readReg64 .x0).toNat 48 a

end Libp2p.Copy.ARM64
