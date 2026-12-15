import Models.IdxDelRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Models.HeapFreeRISCV64Path
import Models.SeenDropTailRISCV64
import Requirements.SeenDropTail
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.SeenDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  key : Address
  table : Address
  count : Address
  caller : Address
  q : Request

abbrev volatile := IdxDel.RISCV64.volatile
abbrev Stable := IdxDel.RISCV64.Stable

def Call.inner (c : Call) : IdxDel.RISCV64.Call :=
  ⟨c.base+24,c.state,c.key,c.table,c.caller,c.q.del⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.writable (c : Call) (a : Address) := a = c.count
def Call.owned (c : Call) (a : Address) := ∃ i < 8, a = address c.count i
def Call.readable (c : Call) (a : Address) (n : Nat) := a = c.count ∧ n = 8

abbrev loadWord := IdxDel.RISCV64.loadWord
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference c.q (IdxDel.RISCV64.storeCell p) (storeWord p) c.state c.count s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  valid : Valid c.q
  counter : loadWord p s c.count = word c.q.used
  aligned : c.count.toNat % 8 = 0
  fits : c.count.toNat + 8 ≤ 2^64
  countPointer : s.regs.get? .x13 = some c.count
  returnPtr : s.regs.get? .x1 = some c.caller
  pc : s.regs.get? .PC = some c.base
  stack : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  body : IdxDel.RISCV64.ImageMapped (p.view s) (c.base+24)
  extent : c.base.toNat + 308 ≤ 2^64
  outside : ∀ j < 308, c.base + word j ≠ c.caller
  inner : c.q.used ≠ 0 → IdxDel.RISCV64.Boundary c.inner p (put s .PC (c.base+24))
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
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
  separate : Separate c.q.del c.state c.key c.table
    (fun a => ∀ x, c.owned x → p.physical a ≠ p.physical x)
  bodyApart : ∀ j < IdxDel.RISCV64.image.length, ∀ x, c.owned x →
    p.physical (c.base+24+word j) ≠ p.physical x
  apart : ∀ a, c.owned a ∨ c.inner.owned a → ∀ b,
    (c.text.Contains b ∨ ∃ i < 2, b = address c.caller i) → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 6) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (topic : Machine) : Segment base stop topic [] topic
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

def prologue (c : Call) :=
  event c.base 0 (some (c.count,8)) :: event c.base 1 ::
    if c.q.used = 0 then [event c.base 2,event c.base 3] else
      [event c.base 4,event c.base 5 (some (c.count,8))]

def events (c : Call) :=
  prologue c ++ if c.q.used = 0 then [] else IdxDel.RISCV64.events c.inner

def Run (c : Call) (s t : Machine) :=
  if c.q.used = 0 then Segment c.base c.caller s (prologue c) t else
    ∃ u, Segment c.base c.caller s (prologue c) u ∧ IdxDel.RISCV64.Run c.inner u t

end Libp2p.SeenDropTail.RISCV64
