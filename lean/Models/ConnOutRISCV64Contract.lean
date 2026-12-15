import Models.ConnOutRISCV64
import Requirements.MsPutRISCV64Equal
import Requirements.NoiseOutRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  conn : Address
  src : Address
  slice : Address
  stack : Address
  caller : Address
  flags : Address
  q : Request

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.frameBase (c : Call) : Address := c.stack - 176
def Call.wholeFrame (c : Call) : Region := ⟨c.frameBase,176⟩
def Call.buf (c : Call) : Address := c.frameBase+32
def Call.head (c : Call) : Region := ⟨c.slice,16⟩
def Call.body (c : Call) : Region := ⟨c.src,c.q.message.span⟩
def Call.state (c : Call) : Region := ⟨c.conn,1680⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.encoder (c : Call) := c.base - 1168
def Call.msText (c : Call) : Region := ⟨c.encoder,MsPut.RISCV64.executableExtent⟩
def Call.noise (c : Call) : NoiseOut.RISCV64.Call :=
  ⟨c.base-9648,c.base+40,c.conn,c.buf,c.frameBase+24,
    BitVec.ofNat 64 c.q.used,BitVec.ofNat 64 c.q.raw,BitVec.ofNat 64 c.q.message.total,c.flags⟩
def Call.noiseText (c : Call) : Region := ⟨c.noise.base,NoiseOut.RISCV64.executableExtent⟩

def Call.owned (c : Call) (a : Address) := c.wholeFrame.Contains a ∨ c.state.Contains a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.msText.Contains a ∨ c.noiseText.Contains a ∨
    c.head.Contains a ∨ c.body.Contains a ∨ ∃ i < 2, a = address c.caller i

inductive Call.readable (c : Call) : Address → Nat → Prop
  | stack (k : Nat) (off : k = 0 ∨ k = 16 ∨ k = 24 ∨ k = 32) : readable c (address c.frameBase k) 8
  | byte (i : Nat) (hi : i < c.q.message.total) : readable c (address (c.frameBase+40) i) 1
  | ms {a n} (h : MsPut.RISCV64.Borrowed c.q.message c.slice c.src a n) : readable c a n
  | noise {a n} (h : NoiseOut.RISCV64.Readable c.noise a n) : readable c a n

def Call.writable (c : Call) (a : Address) :=
  a = c.frameBase ∨ a = c.frameBase+16 ∨ a = c.buf ∨ NoiseOut.RISCV64.Writable c.noise a

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  connPtr : s.regs.get? .x10 = some c.conn
  srcPtr : s.regs.get? .x11 = some c.src
  slicePtr : s.regs.get? .x12 = some c.slice
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  msValid : c.msText.Valid
  noiseValid : c.noiseText.Valid
  lower : 9648 ≤ c.base.toNat
  frameValid : c.wholeFrame.Valid
  space : 176 ≤ c.stack.toNat
  connValid : c.state.Valid
  headValid : c.head.Valid
  bodyValid : c.body.Valid
  image : ImageMapped (p.view s) c.base
  msImage : MsPut.RISCV64.ImageMapped (p.view s) c.encoder
  noiseImage : NoiseOut.RISCV64.ImageMapped (p.view s) c.noise.base
  resumeExecutable : p.executable (c.base+40)
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  outsideMs : ∀ site ∈ MsPut.RISCV64.sites, c.encoder + BitVec.ofNat 64 site.offset ≠ c.caller
  outsideNoise : ∀ site ∈ NoiseOut.RISCV64.sites, c.noise.base + BitVec.ofNat 64 site.offset ≠ c.caller
  connAligned : c.conn.toNat % 8 = 0
  sliceAligned : c.slice.toNat % 8 = 0
  srcAligned : c.src.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (fun a => mappedBytes (p.view s) a 8) (p.view s).byteAt c.conn c.src c.slice c.q
  flagsWord : mappedBytes (p.view s) (c.conn+8) 8 = c.flags
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.msText a n ∨ Span c.noiseText a n) →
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
  writeByte : ∀ t, Stable p s t → ∀ a, c.owned a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a
  privateStack : physicalApart p c.wholeFrame c.state

def event (base : Address) (i : Fin 28) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def initial (c : Call) : List Observation :=
  [event c.base 0,event c.base 1 (some (c.frameBase,8)),event c.base 2 (some (c.frameBase+16,8)),
   event c.base 3,event c.base 4,event c.base 5]

def between (c : Call) : List Observation :=
  [event c.base 6 (some (c.frameBase+16,8)),event c.base 7,event c.base 8,event c.base 9]

def prepare (c : Call) : List Observation :=
  [event c.base 11 (some (c.frameBase+16,8)),event c.base 12 (some (c.frameBase+24,8)),
    event c.base 13,event c.base 14,event c.base 15,event c.base 16 (some (c.buf,8)),event c.base 17]

def copying (c : Call) (i : Nat) : Nat → List Observation
  | 0 => [event c.base 18]
  | n+1 =>
    [event c.base 18,event c.base 19,event c.base 20 (some (address (c.frameBase+40) i,1)),
     event c.base 21,event c.base 22 (some (address (dest c.conn c.q) i,1)),
     event c.base 23,event c.base 24] ++ copying c (i+1) n

def restore (c : Call) : List Observation :=
  [event c.base 25 (some (c.frameBase,8)),event c.base 26,event c.base 27]

def afterCall (c : Call) : List Observation :=
  [event c.base 10] ++ (if fits c.q then prepare c ++ copying c 0 c.q.message.total else []) ++ restore c

def spills (c : Call) (p : Mapping) (s : Machine) := patchWord s (p.physical c.frameBase) c.caller
def saved (c : Call) (p : Mapping) (s : Machine) :=
  patchWord (spills c p s) (p.physical (c.frameBase+16)) c.conn
def stage (c : Call) (p : Mapping) (s : Machine) :=
  MsPut.RISCV64.expected p (saved c p s) c.buf c.q.message
def booked (c : Call) (p : Mapping) (s : Machine) :=
  book (MsPut.RISCV64.store p) c.conn c.q (stage c p s) (some (c.frameBase+24))
def expected (c : Call) (p : Mapping) (s : Machine) :=
  reference (MsPut.RISCV64.store p) (MsPut.RISCV64.writeByte p) c.conn c.q (stage c p s) (some (c.frameBase+24))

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

def Run (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∃ a u d v, Segment c.base c.caller s (initial c) a ∧
    MsPut.RISCV64.Boundary p a c.encoder c.slice c.src c.buf (c.base+24) c.q.message ∧
    MsPut.RISCV64.Run a u c.encoder c.slice c.src c.buf (c.base+24) c.q.message ∧
    Segment c.base c.caller u (between c) d ∧ NoiseOut.RISCV64.Entry c.noise p d ∧
    NoiseOut.RISCV64.Run c.noise d v ∧ Segment c.base c.caller v (afterCall c) t

end Libp2p.ConnOut.RISCV64
