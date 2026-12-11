import Models.ByteEqualityARM64

namespace Libp2p.ByteEquality.ARM64

open Arm64

structure Descriptor where
  leftExtent : Address
  leftOffset : Address
  rightExtent : Address
  rightOffset : Address
  count : Address
  deriving DecidableEq

def descriptor (s : State) : Descriptor :=
  let arg := s.readReg64 .x0
  ⟨s.mem.read64 arg, s.mem.read64 (arg + 8), s.mem.read64 (arg + 16),
    s.mem.read64 (arg + 24), s.mem.read64 (arg + 32)⟩

def Descriptor.toJob (j : Descriptor) : Job :=
  ⟨j.leftExtent.toNat, j.leftOffset.toNat, j.rightExtent.toNat,
    j.rightOffset.toNat, j.count.toNat⟩

def leftOffsetBad (j : Descriptor) : Prop := j.leftExtent.toNat < j.leftOffset.toNat
def leftCountBad (j : Descriptor) : Prop := (j.leftExtent - j.leftOffset).toNat < j.count.toNat
def rightOffsetBad (j : Descriptor) : Prop := j.rightExtent.toNat < j.rightOffset.toNat
def rightCountBad (j : Descriptor) : Prop := (j.rightExtent - j.rightOffset).toNat < j.count.toNat

instance (j : Descriptor) : Decidable (leftOffsetBad j) := by unfold leftOffsetBad; infer_instance
instance (j : Descriptor) : Decidable (leftCountBad j) := by unfold leftCountBad; infer_instance
instance (j : Descriptor) : Decidable (rightOffsetBad j) := by unfold rightOffsetBad; infer_instance
instance (j : Descriptor) : Decidable (rightCountBad j) := by unfold rightCountBad; infer_instance

def setupSites (j : Descriptor) : List Site :=
  [0, 1, 2] ++ if leftOffsetBad j then [] else
    [3, 4, 5, 6] ++ if leftCountBad j then [] else
      [7, 8, 9, 10] ++ if rightOffsetBad j then [] else
        [11, 12, 13] ++ if rightCountBad j then [] else [14, 15, 16, 17]

def setupEvent (base job : Address) (site : Site) : Event :=
  (pcAt base site, match site.val with
   | 0 => [⟨job, 8, false⟩, ⟨job + 8, 8, false⟩]
   | 4 => [⟨job + 32, 8, false⟩]
   | 8 => [⟨job + 16, 8, false⟩, ⟨job + 24, 8, false⟩]
   | _ => [])

def jobReadable (s : State) : Prop :=
  (s.mem.canRead (s.readReg64 .x0) 8 = true) ∧
  (s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) ∧
  (s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) ∧
  (s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true) ∧
  (s.mem.canRead (s.readReg64 .x0 + 32#64) 8 = true)

def loopSites : List Site := [18, 19, 20, 21, 22, 23, 24]

def loopEvents (base left right : Address) : List Event :=
  [(pcAt base 18, []), (pcAt base 19, [⟨left, 1, false⟩]),
   (pcAt base 20, [⟨right, 1, false⟩]), (pcAt base 21, []),
   (pcAt base 22, []), (pcAt base 23, []), (pcAt base 24, [])]

def byteAt (mem : Memory) (origin : Address) (i : Nat) : BitVec 8 :=
  mem.read8 (origin + BitVec.ofNat 64 i)

def repeatEvents (base left right : Address) (start : Nat) : Nat → List Event
  | 0 => []
  | n + 1 =>
    loopEvents base (left + BitVec.ofNat 64 start) (right + BitVec.ofNat 64 start) ++
      repeatEvents base left right (start + 1) n

def OutputSeparated (base address : Address) : Prop :=
  ∀ (site : Site) (j : Fin 4) (i : Nat), i < 8 →
    pcAt base site + BitVec.ofNat 64 j.val ≠ address + BitVec.ofNat 64 i

def successSites : List Site := [18, 25, 26, 27, 28, 29, 30, 31, 32, 33]
def rejectSites : List Site := [34, 35]

def successEvents (base out : Address) : List Event :=
  successSites.map fun site => (pcAt base site, if site = 27 then [⟨out, 8, true⟩] else [])

def rejectEvents (base : Address) : List Event :=
  rejectSites.map fun site => (pcAt base site, [])

def callSites (j : Descriptor) : List Site :=
  setupSites j ++ if j.toJob.Valid then
    (List.replicate j.count.toNat loopSites).flatten ++ successSites
  else rejectSites

def callEvents (base job left right out : Address) (j : Descriptor) : List Event :=
  (setupSites j).map (setupEvent base job) ++ if j.toJob.Valid then
    repeatEvents base (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat ++
      successEvents base out
  else rejectEvents base

def trace (base : Address) (s : State) : List Event :=
  callEvents base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
    (s.readReg64 .x3) (descriptor s)

end Libp2p.ByteEquality.ARM64
