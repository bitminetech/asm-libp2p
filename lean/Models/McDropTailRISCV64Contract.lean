import Models.IdxDelRISCV64Schedule
import Models.MuxRstRISCV64RAM
import Models.HeapFreeRISCV64Path
import Models.McDropTailRISCV64
import Requirements.McDropTail
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.McDropTail.RISCV64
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
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .x1 | .x2 | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t


def Call.frame (c : Call) := c.stack - 32
def Call.free (c : Call) : HeapFree.RISCV64.Call :=
  ⟨c.base-37136,c.state,c.key,c.frame,c.base+36,c.q.heap⟩
def Call.del (c : Call) : IdxDel.RISCV64.Call :=
  ⟨c.base-1392,cells c.state c.q,c.key+8,table c.state c.q,c.base+92,c.q.del⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.stackWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+24
def Call.writable (c : Call) (a : Address) :=
  c.stackWord a ∨ a = flag c.state c.q ∨ a = count c.state
def Call.readable (c : Call) (a : Address) (n : Nat) := n = 8 ∧
  (c.stackWord a ∨ a = count c.state ∨ a = c.key+32 ∨ a = c.state+1392 ∨ a = c.state+1408)
def Call.localBytes (c : Call) (x : Word) := ∃ a, c.stackWord a ∧ Byte a 8 x
def Call.prior (c : Call) (x : Word) := c.localBytes x ∨ Changed c.state c.q x
def Call.owned (c : Call) (x : Word) := c.prior x ∨ c.del.owned x
def Alias (p : Mapping) (P : Word → Prop) (x : Word) := ∃ a, P a ∧ p.physical x = p.physical a
abbrev loadWord := IdxDel.RISCV64.loadWord
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+24) c.caller
def spill (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s c.frame c.state) (c.frame+8) c.key
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference c.q (storeWord p) (IdxDel.RISCV64.storeCell p) c.state (spill c p) id (saved c p s)
def freeState (c : Call) (s : Machine) :=
  put (put (put s .x1 c.free.caller) .x2 c.frame) .PC c.free.base
def delState (c : Call) (s : Machine) :=
  put (put (put (put (put (put s .x1 c.del.caller) .x2 c.frame)
    .x10 c.del.state) .x11 c.del.key) .x12 c.del.table) .PC c.del.base

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  valid : Valid c.q
  data : Metadata (loadWord p s) c.state c.key c.q
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.key
  returnPtr : s.regs.get? .x1 = some c.caller
  pc : s.regs.get? .PC = some c.base
  stack : s.regs.get? .x2 = some c.stack
  stackAligned : c.stack.toNat % 16 = 0
  room : 32 ≤ c.stack.toNat
  access : ∀ a, c.readable a 8 ∨ c.writable a → a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ 2^64
  textValid : c.text.Valid
  image : ImageMapped (p.view s) c.base
  lower : 37136 ≤ c.base.toNat
  free : c.q.used ≠ 0 → HeapFree.RISCV64.Boundary c.free p (freeState c s)
  del : c.q.used ≠ 0 → IdxDel.RISCV64.Boundary c.del p (delState c s)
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
  heapMap : ∀ x ∈ HeapFree.reference c.q.heap, ∀ i < 8,
    p.physical (c.state+word x.1+word i) = p.physical (c.state+word x.1)+word i
  freeCode : Clear (Alias p c.localBytes) c.free.base HeapFree.RISCV64.image.length
  delCode : Clear (Alias p c.prior) c.del.base IdxDel.RISCV64.image.length
  heapData : ∀ x ∈ HeapFree.inputFields c.q.heap, Clear (Alias p c.localBytes) (c.state+word x.1) 8
  argument : Clear (Alias p c.localBytes) c.key 8
  delData : DisjointData c.state c.key c.q (Alias p c.prior)
  metadataClear : ∀ a, c.readable a 8 → ¬c.stackWord a →
    Clear (Alias p (fun x => c.localBytes x ∨ HeapByte c.state c.q x ∨ Byte (flag c.state c.q) 8 x)) a 8
  afterCount : ∀ a, a = c.state+1392 ∨ a = c.state+1408 → Clear (Alias p c.prior) a 8
  stackApart : ∀ a, c.stackWord a → ∀ b, c.stackWord b → a ≠ b →
    Clear (Alias p (Byte b 8)) a 8
  reserved : ∀ a, c.stackWord a → Clear (Alias p (fun x => Changed c.state c.q x ∨ c.del.owned x)) a 8
  countOutside : ¬c.stackWord (count c.state)
  rowOutside : ¬c.stackWord (c.key+32)
  entriesOutside : ¬c.stackWord (c.state+1392)
  indexOutside : ¬c.stackWord (c.state+1408)
  apart : ∀ j < RISCV64.image.length, ¬Alias p c.owned (c.base+word j)
  resumeApart : Clear (Alias p c.owned) c.caller 2

def event (base : Address) (i : Fin 26) (data : Option (Address × Nat) := none) : Observation :=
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

def startTrace (c : Call) :=
  [event c.base 0,event c.base 1 (some (c.frame+24,8)),event c.base 2 (some (count c.state,8)),event c.base 3]
def emptyTrace (c : Call) := startTrace c ++ [event c.base 4,event c.base 5]
def firstTrace (c : Call) := startTrace c ++
  [event c.base 6 (some (c.frame,8)),event c.base 7 (some (c.frame+8,8)),event c.base 8]
def middleTrace (c : Call) :=
  [event c.base 9 (some (c.frame,8)),event c.base 10 (some (c.frame+8,8)),
   event c.base 11 (some (c.key+32,8)),event c.base 12,event c.base 13 (some (flag c.state c.q,8)),
   event c.base 14 (some (count c.state,8)),event c.base 15,event c.base 16 (some (count c.state,8)),
   event c.base 17 (some (c.state+1392,8)),event c.base 18,event c.base 19 (some (c.state+1408,8)),
   event c.base 20,event c.base 21,event c.base 22]
def lastTrace (c : Call) := [event c.base 23 (some (c.frame+24,8)),event c.base 24,event c.base 25]
def events (c : Call) :=
  (if c.q.used = 0 then emptyTrace c else firstTrace c ++ HeapFree.RISCV64.events c.free ++
    middleTrace c ++ IdxDel.RISCV64.events c.del) ++ lastTrace c
def Run (c : Call) (s t : Machine) :=
  ∃ v, (if c.q.used = 0 then Segment c.base c.caller s (emptyTrace c) v else
    ∃ x y z, Segment c.base c.caller s (firstTrace c) x ∧ HeapFree.RISCV64.Run c.free x y ∧
      Segment c.base c.caller y (middleTrace c) z ∧ IdxDel.RISCV64.Run c.del z v) ∧
    Segment c.base c.caller v (lastTrace c) t

end Libp2p.McDropTail.RISCV64
