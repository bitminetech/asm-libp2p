import Requirements.GSSendIdsRISCV64Equal
import Models.GSIDontWantRISCV64
import Requirements.GSIDontWant
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.size⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,48⟩
def Call.buffers (c : Call) : Region := ⟨c.request+48,196712⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = c.request+48+40
def Call.extra (c : Call) : Region := ⟨c.frame-64,64⟩
def Call.scratch (c : Call) (a : Address) := c.localMem.Contains a ∨ c.extra.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.extra.Contains a ∨ c.buffers.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 32 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.state+1168 ∨ a = c.request ∨ a = c.state+1336 ∨
    a = c.state+1328 ∨ a = c.request+16 ∨ a = c.request+8 ∨ a = c.request+32 ∨
    a = c.request+24 ∨ (a.toNat % 8 = 0 ∧ ∃ i, i+8 ≤ c.q.size ∧ a = c.state+word i))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller) (c.frame+16) c.state) (c.frame+24) c.request

def spilled (c : Call) (p : Mapping) (a : Word) (n : Nat) (d : Word) (s : Machine) :=
  let m := storeWord p s (c.frame+32) (word n)
  let m := storeWord p m (c.frame+40) a
  storeWord p m (c.frame+48) d

def passed (c : Call) (p : Mapping) (a : Word) (n : Nat) (d : Word) (s : Machine) :=
  storeWord p (spilled c p a n d s) (c.request+48+40) a

def sendCall (c : Call) (x : Entry) : GSSendIds.RISCV64.Call :=
  ⟨c.base-52528,c.state,c.request+48,c.frame,c.base+168,x.packet⟩
def submit (c : Call) (p : Mapping) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Machine) :=
  GSSendIds.RISCV64.result (sendCall c x) p (passed c p a n d m)
def next (c : Call) (p : Mapping) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Machine) :=
  if eligible c.q a x then submit c p a n d x m else m
def result (c : Call) (p : Mapping) (s : Machine) :=
  if active c.q then reference (submit c p) c.q c.q.start c.q.first c.q.rows (spills c p s)
  else spills c p s

def Args (c : Call) (t : Machine) (pc lr y : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some y
structure RowAt (c : Call) (p : Mapping) (s : Machine)
    (a d : Word) (x : Entry) (n : Nat) (m : Machine) : Prop where
  fields : Row (loadWord p m) c.state a d x
  tagR : c.readable (c.state+a) 8
  flagsR : c.readable (c.state+a+72) 8
  streamR : c.readable (c.state+a+80) 8
  memberR : c.readable (c.state+d) 8
  sendSpace : eligible c.q a x → ∀ v, (sendCall c x).full v → c.edits v
  invoke : eligible c.q a x → ∀ t, Stable p s t →
    Args c t (c.base-52528) (c.base+168) (c.request+48) →
    t.mem = (passed c p a n d m).mem → GSSendIds.RISCV64.Boundary (sendCall c x) p t

def RowsAt (c : Call) (p : Mapping) (s : Machine) : Word → Word → List Entry → Machine → Prop
  | _, _, [], _ => True
  | a, d, x::xs, m => RowAt c p s a d x (xs.length+1) m ∧
    RowsAt c p s (a+184) (d+c.q.stride) xs (next c p a (xs.length+1) d x m)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 144 ≤ c.stack.toNat
  extraValid : c.extra.Valid
  extraApart : ∀ a, c.extra.Contains a → ¬c.stateMem.Contains a
  stateValid : c.stateMem.Valid
  bufferValid : c.buffers.Valid
  separate : ∀ a, c.buffers.Contains a → ¬c.stateMem.Contains a ∧ ¬c.extra.Contains a
  requestBound : c.request.toNat + 196760 ≤ 2^64
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  requestAligned : c.request.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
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
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  sendEven : (c.base-52528).toNat % 2 = 0
  extent : 52528 ≤ c.base.toNat
  fields : Header (loadWord p s) c.state c.request c.q
  rows : active c.q → RowsAt c p s c.q.start c.q.first c.q.rows (spills c p s)

def event (base : Address) (i : Fin 56) (data : Option (Address × Nat) := none) : Observation :=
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

def startPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.state+1168,8)),
   event c.base 5]

def thresholdPath (c : Call) : List Observation :=
  [event c.base 6 (some (c.request,8)),
   event c.base 7]

def beginScanPath (c : Call) : List Observation :=
  [event c.base 8 (some (c.state+1336,8)),
   event c.base 9 (some (c.state+1328,8)),
   event c.base 10 (some (c.request+16,8))]

def testPath (c : Call) : List Observation :=
  [event c.base 11]

def senderPath (c : Call) : List Observation :=
  [event c.base 12 (some (c.request+8,8)),
   event c.base 13]

def tagPath (c : Call) (a : Word) : List Observation :=
  [event c.base 14,
   event c.base 15 (some (c.state+a,8)),
   event c.base 16,
   event c.base 17,
   event c.base 18]

def flagsPath (c : Call) (a : Word) : List Observation :=
  [event c.base 19 (some (c.state+a+72,8)),
   event c.base 20,
   event c.base 21,
   event c.base 22]

def streamPath (c : Call) (a : Word) : List Observation :=
  [event c.base 23 (some (c.state+a+80,8)),
   event c.base 24,
   event c.base 25]

def memberPath (c : Call) (d : Word) : List Observation :=
  [event c.base 26,
   event c.base 27 (some (c.state+d,8)),
   event c.base 28,
   event c.base 29,
   event c.base 30]

def partialPath (c : Call) : List Observation :=
  [event c.base 31,
   event c.base 32,
   event c.base 33 (some (c.request+32,8)),
   event c.base 34,
   event c.base 35]

def sendPath (c : Call) : List Observation :=
  [event c.base 36 (some (c.frame+32,8)),
   event c.base 37 (some (c.frame+40,8)),
   event c.base 38 (some (c.frame+48,8)),
   event c.base 39,
   event c.base 40 (some (c.request+48+40,8)),
   event c.base 41]

def restorePath (c : Call) : List Observation :=
  [event c.base 42 (some (c.frame+16,8)),
   event c.base 43 (some (c.frame+24,8)),
   event c.base 44 (some (c.frame+32,8)),
   event c.base 45 (some (c.frame+40,8)),
   event c.base 46 (some (c.frame+48,8))]

def advancePath (c : Call) : List Observation :=
  [event c.base 47 (some (c.request+24,8)),
   event c.base 48,
   event c.base 49,
   event c.base 50,
   event c.base 51]

def exitPath (c : Call) : List Observation :=
  [event c.base 52,
   event c.base 53 (some (c.frame,8)),
   event c.base 54,
   event c.base 55]

inductive Block where
  | code (xs : List Observation)
  | transmit (x : Entry)

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code path => Segment c.base c.caller u path v
  | .transmit x => GSSendIds.RISCV64.Boundary (sendCall c x) p u ∧
      GSSendIds.RISCV64.Run (sendCall c x) p u v

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ t, Piece c p u t k ∧ Chain c p t v ks

def gates (c : Call) (a d : Word) (x : Entry) : List Block :=
  .code (senderPath c) ::
  if a = c.q.sender then [] else .code (tagPath c a) ::
  if tag x ≠ 1 then [] else .code (flagsPath c a) ::
  if caps x ≠ 10 then [] else .code (streamPath c a) ::
  if x.packet.push.outbound = -1 then [] else .code (memberPath c d) ::
  if sub x ≠ 3 then [] else [.code (partialPath c)]

def delivery (c : Call) (a _d : Word) (x : Entry) : List Block :=
  if eligible c.q a x then [.code (sendPath c),.transmit x,.code (restorePath c)] else []

def scan (c : Call) : Word → Word → List Entry → List Block
  | _, _, [] => [.code (testPath c)]
  | a, d, x::xs => .code (testPath c) :: (gates c a d x ++ delivery c a d x ++
      (.code (advancePath c) :: scan c (a+184) (d+c.q.stride) xs))

def route (c : Call) : List Block :=
  .code (startPath c) :: (if c.q.threshold = 0 then [] else [.code (thresholdPath c)]) ++
  (if active c.q then .code (beginScanPath c) :: scan c c.q.start c.q.first c.q.rows else []) ++
  [.code (exitPath c)]

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.GSIDontWant.RISCV64
