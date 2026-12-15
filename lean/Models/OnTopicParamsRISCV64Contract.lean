import Models.TopicGetScanRISCV64Schedule
import Models.HeapFreeRISCV64Path
import Models.OnTopicParamsRISCV64
import Requirements.OnTopicParams
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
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
  out : Address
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


def Call.arg (c : Call) : Region := ⟨c.key,440⟩
def Call.buf (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.start (c : Call) := c.base - 82
def Call.code (c : Call) : Region := ⟨c.start,234⟩
def Call.row (c : Call) (i : Nat) := record c.state c.q i
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.arg.Contains a ∨ c.code.Contains a ∨ ∃ i < 2, a = address c.caller i

def Call.writable (c : Call) (a : Address) :=
  a = c.out ∨ ∃ i < c.q.entries.length, a = c.row i ∨ a = c.row i+8 ∨
    ∃ j < 55, a = c.row i+16+displacement j

def Call.owned (c : Call) (a : Address) :=
  ∃ w, c.writable w ∧ ∃ j < 8, a = address w j

def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ ((∃ i < c.q.entries.length, a = c.row i ∨ a = c.row i+8) ∨ (∃ j < 55, a = c.key+displacement j))

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p) c.state c.out c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  scan : TopicGet.Scan.RISCV64.Boundary p s c.start c.state c.key c.out c.caller c.q.toRequest
  startTable : 2008 ≤ c.q.table
  argValid : c.arg.Valid
  codeValid : c.code.Valid
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.arg.Contains a → ¬c.buf.Contains a ∧ ¬TopicGet.Scan.RISCV64.OutByte c.out a
  flags : FlagsAt (loadWord p s) c.state c.q
  fields : KeyAt (loadWord p s) c.key c.q
  alignedWrite : ∀ a, c.writable a → a.toNat % 8 = 0
  alignedRead : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  resumeExecutable : p.executable c.caller
  multiplyProfile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ enabled,
      (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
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

def event (base : Address) (i : Fin 38) (data : Option (Address × Nat) := none) : Observation :=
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

def copyTrace (c : Call) (row : Address) (i : Nat) :=
  [event c.base 20,event c.base 21 (some (c.key+displacement i,8)),event c.base 22,
    event c.base 23 (some (row+16+displacement i,8)),event c.base 24,event c.base 25]

def copies (c : Call) (row : Address) (i : Nat) : Nat → List Observation
  | 0 => []
  | n+1 => copyTrace c row i ++ copies c row (i+1) n

def markTrace (c : Call) (row : Address) :=
  [event c.base 12,event c.base 13 (some (row,8)),event c.base 14,event c.base 15 (some (row+8,8)),
    event c.base 16,event c.base 17,event c.base 18,event c.base 19]

def updateTrace (c : Call) (row : Address) :=
  [event c.base 27 (some (row+8,8)),event c.base 28,event c.base 29 (some (row+8,8)),
    event c.base 30,event c.base 31,event c.base 32,event c.base 33,event c.base 19]

def tailTrace (c : Call) := [event c.base 26]

def walk (c : Call) (row : Address) : List Entry → List Observation
  | [] => [event c.base 6,event c.base 34]
  | e :: es => [event c.base 6,event c.base 7 (some (row,8)),event c.base 8] ++
      if e.used then [event c.base 9,event c.base 10,event c.base 11] ++ walk c (row+456) es
      else markTrace c row ++ (copies c row 0 55 ++ tailTrace c)

def startTrace (c : Call) := [event c.base 0,event c.base 1]
def missTrace (c : Call) := [event c.base 2,event c.base 3,event c.base 4,event c.base 5]
def finishTrace (c : Call) := [event c.base 35 (some (c.out,8)),event c.base 36,event c.base 37]
def events (c : Call) :=
  startTrace c ++ (if search c.q = sentinel then missTrace c ++ walk c (c.row 0) c.q.entries else
    updateTrace c (c.row (search c.q).toNat) ++ (copies c (c.row (search c.q).toNat) 38 17 ++ tailTrace c)) ++
    finishTrace c

def searchEvents (c : Call) :=
  TopicGet.Scan.RISCV64.headerTrace c.start c.state c.key ++
    TopicGet.Scan.RISCV64.loopTrace c.start (TopicFind.proposal c.key c.q.toRequest) (c.row 0)
      (TopicFind.name c.q.toRequest) c.q.entries

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u, TopicGet.Scan.RISCV64.ClosedExecution c.start c.caller
    (TopicGet.Scan.RISCV64.PeerSafe p c.start c.state c.key c.out c.caller c.q.toRequest) s (searchEvents c) u ∧
    Segment c.base c.caller u (events c) t

def fullImage := TopicGet.Scan.RISCV64.image.take 82 ++ image

end Libp2p.OnTopicParams.RISCV64
