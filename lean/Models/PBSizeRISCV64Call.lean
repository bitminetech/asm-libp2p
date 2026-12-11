import Models.PBSizeRISCV64
import Models.RISCV64Placement
import Reference.PBSize

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x5 | .x6 | .x7 | .x28 | .x29 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Profile (s : Machine) : Prop :=
  (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

inductive Borrowed (field length : Address) : Address → Prop
  | field : Borrowed field length field
  | length : Borrowed field length length

/-- Ordinary page and machine permissions, stable after leaf register changes
    and permitted stores. All virtual addresses are independent of memory contents. -/
structure Boundary (p : Placement) (initial : Machine)
    (base field length output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  fieldValid : (⟨field, 8⟩ : Region).Valid
  lengthValid : (⟨length, 8⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  fieldAligned : field.toNat % 8 = 0
  lengthAligned : length.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, Borrowed field length a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Borrowed field length a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → VarintLength.RISCV64.OrdinaryWordWrite t output (p.physical output)
  contiguous : ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) = p.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateInputs : ∀ a, Borrowed field length a → ∀ i < 8, ∀ j < 8,
    p.physical (a + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

def prepared (base : Address) (i : Fin 22) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base i)

def writeAdvanced (base : Address) (i : Fin 22) (s : Machine) (r : Register)
    (v : RegisterType r) : Machine :=
  put (put (prepared base i s) r v) .PC (sequentialTarget base i)

def jumpAdvanced (base : Address) (i : Fin 22) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base i s) .nextPC target) .PC target

def fallthrough (base : Address) (i : Fin 22) (s : Machine) : Machine :=
  put (prepared base i s) .PC (sequentialTarget base i)

def stored (base physical value : Address) (s : Machine) : Machine :=
  put (VarintLength.RISCV64.patchWord (prepared base 17 s) physical value) .PC (sequentialTarget base 17)

/-- Each listed instruction executes only after its exact live fetch and Sail decode. -/
inductive StepAt (base : Address) (i : Fin 22) (s t : Machine) : Prop where
  | step (pc : s.regs.get? .PC = some (sitePC base i))
      (fetched : (LeanRV64D.Functions.fetch ()).run s =
        .ok (VarintLength.RISCV64.Encoding.fetchResult (siteAt i).encoding) s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)

inductive Run (base : Address) : List (Fin 22) → Machine → Machine → Prop where
  | refl (s : Machine) : Run base [] s s
  | next {i trace s t u} : StepAt base i s t → Run base trace t u → Run base (i :: trace) s u

inductive FirstReturn (base stop : Address) : List (Fin 22) → Machine → Machine → Prop where
  | done {s : Machine} : s.regs.get? .PC = some stop → FirstReturn base stop [] s s
  | next {i s t final trail} : s.regs.get? .PC ≠ some stop → StepAt base i s t →
      FirstReturn base stop trail t final → FirstReturn base stop (i :: trail) s final

abbrev Writes := List (Address × BitVec 8)

def patchPeer (s : Machine) (write : Address × BitVec 8) : Machine :=
  VarintLength.RISCV64.patchByte s write.1 write.2

def applyPeerWrites (s : Machine) (writes : Writes) : Machine := writes.foldl patchPeer s

def PeerSafe (p : Placement) (base field length output address : Address) : Prop :=
  p.ordinary address ∧
  (∀ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) ≠ address) ∧
  (∀ i < 8, p.physical (field + BitVec.ofNat 64 i) ≠ address) ∧
  (∀ i < 8, p.physical (length + BitVec.ofNat 64 i) ≠ address) ∧
  (∀ i < 8, address ≠ p.physical output + BitVec.ofNat 64 i)

def access (s : Machine) (i : Fin 22) : Option Address :=
  if i = 0 then s.regs.get? .x10
  else if i = 1 then s.regs.get? .x11
  else if i = 17 then s.regs.get? .x12 else none

def publicAddress (field length output : Address) (i : Fin 22) : Option Address :=
  if i = 0 then some field else if i = 1 then some length
  else if i = 17 then some output else none

def ClosedStep (p : Placement) (base field length output : Address) (i : Fin 22) (s t : Machine) : Prop :=
  access s i = publicAddress field length output i ∧
  ∀ writes : Writes, (∀ w ∈ writes, PeerSafe p base field length output w.1) →
    StepAt base i (applyPeerWrites s writes) (applyPeerWrites t writes)

inductive ClosedRun (p : Placement) (base field length output : Address) :
    List (Fin 22) → Machine → Machine → Prop where
  | refl (s : Machine) : ClosedRun p base field length output [] s s
  | next {i trail s t final} : ClosedStep p base field length output i s t →
      ClosedRun p base field length output trail t final →
      ClosedRun p base field length output (i :: trail) s final

inductive Observed (base : Address) : List (Fin 22 × Option Address) → Machine → Machine → Prop where
  | refl (s : Machine) : Observed base [] s s
  | next {i trail s t final} : StepAt base i s t → Observed base trail t final →
      Observed base ((i, access s i) :: trail) s final

inductive Interleaves (base : Address) :
    List (Fin 22 × Option Address) → List Writes → Machine → Machine → Prop where
  | done (s : Machine) (peer : Writes) :
      Interleaves base [] [peer] s (applyPeerWrites s peer)
  | next {i trail slots s t final} (peer : Writes) :
      StepAt base i (applyPeerWrites s peer) t → Interleaves base trail slots t final →
      Interleaves base ((i, access (applyPeerWrites s peer) i) :: trail) (peer :: slots) s final

def publicTrace (field length output : Address) (sites : List (Fin 22)) :
    List (Fin 22 × Option Address) := sites.map fun i => (i, publicAddress field length output i)

def loopSite (first : Bool) (i : Fin 4) : Fin 22 :=
  ⟨(if first then 7 else 11) + i.val, by cases first <;> simp <;> omega⟩

def exitSite (first : Bool) : Fin 22 := if first then 11 else 15

def loopPath (first : Bool) (n : Nat) : List (Fin 22) :=
  (List.replicate n [loopSite first 0, loopSite first 1, loopSite first 2, loopSite first 3]).flatten
    ++ [loopSite first 0]

def finishPath (overflow : Bool) : List (Fin 22) :=
  if overflow then [15, 16, 20, 21] else [15, 16, 17, 18, 19]

def invocationPath (field length : UInt64) : List (Fin 22) :=
  [0, 1, 2, 3, 4, 5, 6] ++
    loopPath true (VarintLength.reference (key field) - 1) ++
    loopPath false (VarintLength.reference length - 1) ++
    finishPath (decide (2^64 ≤ size field length))

end Libp2p.PBSize.RISCV64
