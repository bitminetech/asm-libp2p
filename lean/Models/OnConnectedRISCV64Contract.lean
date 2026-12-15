import Requirements.MsPutRISCV64Equal
import Models.HeapFreeRISCV64Path
import Models.OnConnectedRISCV64
import Requirements.OnConnected
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  actions : Address
  input : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.arg (c : Call) : Region := ⟨c.input,24⟩
def Call.conn (c : Call) : Region := ⟨c.state,extent c.q⟩
def Call.out (c : Call) : Region := ⟨c.actions,32⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.slot (c : Call) := record c.state c.q
def Call.dst (c : Call) := dest c.slot c.q
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.out.Contains a ∨ c.arg.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  commit c.q ∧ (a = c.slot ∨ a = c.slot+8 ∨ a = c.slot+152 ∨ a = c.slot+1624)
def Call.src (c : Call) := c.actions
def Call.owned (c : Call) (a : Address) :=
  (∃ w, c.writable w ∧ ∃ j < 8, a = address w j) ∨ (commit c.q ∧ ∃ i < 28, a = address c.dst i)
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (a = c.input+16 ∨ a = c.state+1304 ∨ a = c.state+1296 ∨
    inTable c.q ∧ (a = c.slot ∨ a = c.slot+8 ∨ a = c.slot+152 ∨ a = c.slot+1624))) ∨
  (n = 1 ∧ commit c.q ∧ ∃ i < 28, a = address c.src i ∨ a = address c.dst i)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) (MsPut.RISCV64.writeByte p) c.state c.q s

def booked (c : Call) (p : Mapping) (s : Machine) := book (storeWord p) c.slot c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  actionPtr : s.regs.get? .x11 = some c.actions
  inputPtr : s.regs.get? .x12 = some c.input
  argValid : c.arg.Valid
  inputAligned : c.input.toNat % 8 = 0
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  connValid : c.conn.Valid
  outValid : c.out.Valid
  actionAligned : c.actions.toNat % 8 = 0
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.conn.Contains a → ¬c.out.Contains a
  borrow : ∀ a, c.arg.Contains a → ¬c.conn.Contains a ∧ ¬c.out.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) (p.view s).byteAt c.state c.actions c.input c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  multiply : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ sub, (currentlyEnabled .Ext_Zmmul).run t = .ok sub t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p s t → ∀ i < 28, commit c.q →
    VarintPut.RISCV64.OrdinaryByteWrite t (address c.dst i) (p.physical (address c.dst i))
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 45) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

def copying (c : Call) (i : Nat) : Nat → List Observation
  | 0 => [event c.base 34]
  | n+1 =>
    [event c.base 34,event c.base 35,event c.base 36 (some (address c.src i,1)),
     event c.base 37,event c.base 38 (some (address c.dst i,1)),
     event c.base 39,event c.base 40] ++ copying c (i+1) n

def finish (c : Call) := [event c.base 43, event c.base 44]
def prepare (c : Call) := [event c.base 22, event c.base 23, event c.base 24 (some (c.slot,8)), event c.base 25, event c.base 26 (some (c.slot+8,8)), event c.base 27, event c.base 28 (some (c.slot+152,8)), event c.base 29 (some (c.slot+1624,8)), event c.base 30, event c.base 31, event c.base 32, event c.base 33]
def events (c : Call) :=
  [event c.base 0 (some (c.input+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.state+1304,8)), event c.base 4] ++
  if inTable c.q then
    [event c.base 5, event c.base 6, event c.base 7 (some (c.state+1296,8)), event c.base 8, event c.base 9, event c.base 10 (some (c.slot,8)), event c.base 11, event c.base 12, event c.base 13, event c.base 14, event c.base 15] ++
    if dialing c.q then
      [event c.base 16 (some (c.slot+8,8)), event c.base 17, event c.base 18] ++
      if tcp c.q then
        [event c.base 19 (some (c.slot+152,8)), event c.base 20, event c.base 21] ++
        if fits c.q then prepare c ++ copying c 0 28 ++ finish c
        else [event c.base 41, event c.base 42]
      else finish c
    else finish c
  else finish c

def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t

end Libp2p.OnConnected.RISCV64
