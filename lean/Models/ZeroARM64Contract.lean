import Models.ZeroARM64Trace
import Models.VarintLengthARM64
import Models.CopyARM64Contract

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)
open Libp2p.Copy.ARM64 (Peer)

def Separated (base address : Address) (width : Nat) : Prop :=
  ∀ (site : Site) (byte : Fin 4) (i : Nat), i < width →
    pcAt base site + BitVec.ofNat 64 byte.val ≠ address + BitVec.ofNat 64 i

def width (wide : Bool) : Nat := if wide then 8 else 1

def loopSite (wide : Bool) : Site := if wide then 11 else 17

def iteration (wide : Bool) : List Site :=
  if wide then [11, 12, 13, 14, 15, 16] else [17, 18, 19, 20, 21]

def storeZero (wide : Bool) (m : Arm64.Memory) (dst : Address) : Arm64.Memory :=
  if wide then m.write64 dst 0 else m.write8 dst 0

def storeMany (wide : Bool) : Nat → Arm64.Memory → Address → Arm64.Memory
  | 0, m, _ => m
  | n + 1, m, dst => storeMany wide n (storeZero wide m dst) (dst + BitVec.ofNat 64 (width wide))

def CanStore (wide : Bool) (base dst : Address) (memory : Arm64.Memory) (n : Nat) : Prop :=
  ∀ i, i < n →
    let address := dst + BitVec.ofNat 64 (width wide * i)
    memory.canWrite address (width wide) = true ∧ Separated base address (width wide)

def descriptor (s : State) : WordJob :=
  ⟨s.mem.read64 (s.readReg64 .x0), s.mem.read64 (s.readReg64 .x0 + 8#64),
    s.mem.read64 (s.readReg64 .x0 + 16#64)⟩

def readable (s : State) : Prop :=
  s.mem.canRead (s.readReg64 .x0) 8 = true ∧
    s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true ∧
    s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true

def setupSites (j : WordJob) : List Site :=
  [0, 1, 2, 3] ++
    if j.extent.toNat < j.offset.toNat then [] else
      [4, 5, 6, 7] ++ if valid j then [8, 9, 10] else []

def loopTrace (wide : Bool) (count : Nat) : List Site :=
  let words := if wide then count / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if wide then [11, 12] else []) ++
    (List.replicate (count - words * 8) (iteration false)).flatten ++ [17, 22, 23]

def writable (base : Address) (s : State) : Prop :=
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  ∀ off width, off + width ≤ j.count.toNat →
    s.mem.canWrite (start + BitVec.ofNat 64 off) width = true ∧
    Separated base (start + BitVec.ofNat 64 off) width

def callTrace (j : WordJob) : List Site :=
  setupSites j ++ if valid j then
    loopTrace (decide ((j.offset &&& 7#64) = 0#64)) j.count.toNat
  else [24, 25]

def outputMemory (s : State) : Arm64.Memory :=
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  let words := if (j.offset &&& 7#64) = 0#64 then j.count.toNat / 8 else 0
  if valid j then
    storeMany false (j.count.toNat - 8 * words) (storeMany true words s.mem start)
      (start + BitVec.ofNat 64 (8 * words))
  else s.mem

def Shadow (m : Arm64.Memory) (plain : Zero.Memory) : Prop :=
  ∀ a, a < 2^64 → UInt8.ofNat (m.read8 (BitVec.ofNat 64 a)).toNat = plain a

def Rest (s : State) : State := ambient (s.setStatus .Running)

def Preserves (s t : State) : Prop :=
  Rest t = Rest s ∧ ∀ r : BitVec 5, 5 ≤ r.toNat →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def data (trace : List Event) : List DataAccess := trace.flatMap Prod.snd

def writes (wide : Bool) (start : Address) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨start, width wide, true⟩ ::
      writes wide (start + BitVec.ofNat 64 (width wide)) n

def callData (job start : Address) (j : WordJob) : List DataAccess :=
  [⟨job, 8, false⟩, ⟨job + 8#64, 8, false⟩] ++
    (if j.extent.toNat < j.offset.toNat then [] else [⟨job + 16#64, 8, false⟩]) ++
    (if valid j then
      let words := if (j.offset &&& 7#64) = 0#64 then j.count.toNat / 8 else 0
      writes true start words ++
        writes false (start + BitVec.ofNat 64 (8 * words)) (j.count.toNat - words * 8)
    else [])

inductive Scheduled (base : Address) : List (List Peer) → List Site → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] [] s (applyStateWrites s last)
  | cpu {i : Site} {sites : List Site} {trail : List Event} {s t final : State} {later : List (List Peer)}
      (first : List Peer) (one : StepAt base i (applyStateWrites s first) t)
      (rest : Scheduled base later sites trail t final) :
      Scheduled base (first :: later) (i :: sites)
        (((applyStateWrites s first).pc, accessAt (applyStateWrites s first) i) :: trail) s final

end Libp2p.Zero.ARM64
