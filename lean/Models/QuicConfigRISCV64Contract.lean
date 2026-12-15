import Models.HeapFreeRISCV64Path
import Models.QuicConfigRISCV64
import Requirements.QuicConfig
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  dst : Address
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


def Call.cfg (c : Call) : Region := ⟨c.state,776⟩
def Call.out (c : Call) : Region := ⟨c.dst,192⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.cfg.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  ∃ j < 24, a = c.dst + word (8*j)
def Call.owned (c : Call) (a : Address) := c.out.Contains a
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧
  ((∃ k < 776, k % 8 = 0 ∧ a = c.state + word k) ∨ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) c.dst c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  outPtr : s.regs.get? .x11 = some c.dst
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  cfgValid : c.cfg.Valid
  outValid : c.out.Valid
  outAligned : c.dst.toNat % 8 = 0
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.cfg.Contains a → ¬c.out.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.state c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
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
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 50) (data : Option (Address × Nat) := none) : Observation :=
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

def events (c : Call) : List Observation :=
  [event c.base 0,
      event c.base 1 (some (c.dst+0,8)),
      event c.base 2,
      event c.base 3 (some (c.dst+8,8)),
      event c.base 4 (some (c.state+8,8)),
      event c.base 5 (some (c.dst+16,8)),
      event c.base 6 (some (c.state+16,8)),
      event c.base 7 (some (c.dst+24,8)),
      event c.base 8 (some (c.state+24,8)),
      event c.base 9 (some (c.dst+32,8)),
      event c.base 10 (some (c.state+32,8)),
      event c.base 11 (some (c.dst+40,8)),
      event c.base 12 (some (c.state+40,8)),
      event c.base 13 (some (c.dst+48,8)),
      event c.base 14 (some (c.state+88,8)),
      event c.base 15 (some (c.dst+56,8)),
      event c.base 16 (some (c.state+96,8)),
      event c.base 17 (some (c.dst+64,8)),
      event c.base 18 (some (c.state+712,8)),
      event c.base 19 (some (c.dst+72,8)),
      event c.base 20 (some (c.state+720,8)),
      event c.base 21 (some (c.dst+80,8)),
      event c.base 22 (some (c.state+184,8)),
      event c.base 23 (some (c.dst+88,8)),
      event c.base 24 (some (c.state+728,8)),
      event c.base 25 (some (c.dst+96,8)),
      event c.base 26 (some (c.state+736,8)),
      event c.base 27 (some (c.dst+104,8)),
      event c.base 28 (some (c.state+744,8)),
      event c.base 29 (some (c.dst+112,8)),
      event c.base 30 (some (c.state+752,8)),
      event c.base 31 (some (c.dst+120,8)),
      event c.base 32 (some (c.state+768,8)),
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36 (some (c.dst+128,8)),
      event c.base 37 (some (c.state+704,8)),
      event c.base 38,
      event c.base 39,
      event c.base 40 (some (c.dst+136,8)),
      event c.base 41 (some (c.state+760,8)),
      event c.base 42 (some (c.dst+144,8)),
      event c.base 43 (some (c.dst+152,8)),
      event c.base 44 (some (c.dst+160,8)),
      event c.base 45 (some (c.dst+168,8)),
      event c.base 46 (some (c.dst+176,8)),
      event c.base 47 (some (c.dst+184,8)),
      event c.base 48,
      event c.base 49]

def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t

end Libp2p.QuicConfig.RISCV64
