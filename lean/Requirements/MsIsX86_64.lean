import Models.MsIsX86_64
import Reference.MsIs
import Requirements.ByteComparisonX86_64Equal

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Disjoint Span)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (applyStateWrites StateEq)
open ByteEquality.X86_64 (Access Fits)
open VarintLength.X86_64 (ambient)

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!
def job (s : Cpu) : Val := s.regs.rsp - 56
def callStack (s : Cpu) : Val := s.regs.rsp - 64
def leftBase (s : Cpu) : Val := s.regs.rdi + 24
def held (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8)
def header (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16)
def count (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx
def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def frame (s : Cpu) : Region := ⟨s.regs.rsp - 80, 88⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.rcx, 8⟩
def recordRegion (s : Cpu) : Region := ⟨s.regs.rdi, 160⟩
def countRegion (s : Cpu) : Region := ⟨s.regs.rdx, 8⟩
def rightRegion (s : Cpu) : Region :=
  ⟨s.regs.rsi, if (count s).toNat ≤ maximumComparedBytes then (count s).toNat else 0⟩

def codeRegions (base : Val) : List Region :=
  [⟨base, image.length⟩, ⟨callee base, ByteComparison.x86Bytes.length⟩,
    ⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩]

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  wrapper : HasImage base s.mem
  compare : ByteComparison.X86_64.ImageLoaded (callee base) s.mem
  bytes : ByteEquality.X86_64.ImageLoaded (ByteComparison.X86_64.callee (callee base)) s.mem
  stackLower : 80 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2 ^ 64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  recordAligned : s.regs.rdi.toNat % 8 = 0
  countAligned : s.regs.rdx.toNat % 8 = 0
  rightAligned : s.regs.rsi.toNat % 8 = 0
  resultAligned : s.regs.rcx.toNat % 8 = 0
  recordValid : (recordRegion s).Valid
  countValid : (countRegion s).Valid
  rightValid : (rightRegion s).Valid
  resultValid : (resultRegion s).Valid
  validCode : ∀ r ∈ codeRegions base, r.Valid
  canonicalCode : ∀ r ∈ codeRegions base, ∀ a, r.Contains a → canonical a = true
  codeDisjoint : (codeRegions base).Pairwise Region.Disjoint
  returnCanonical : canonical (returnAddress s) = true
  returnOutside : ∀ r ∈ codeRegions base, ¬ r.Contains (returnAddress s)
  framePrivate : ∀ r ∈ [recordRegion s, countRegion s, rightRegion s, resultRegion s] ++
    codeRegions base, (frame s).Disjoint r
  resultPrivate : ∀ r ∈ [recordRegion s, countRegion s, rightRegion s] ++ codeRegions base,
    (resultRegion s).Disjoint r

def result (s : Cpu) : Val :=
  ByteEquality.X86_64.resultValue
    (isMatch (held s).toNat (header s).toNat (count s).toNat
      (ByteEquality.X86_64.snapshot s.mem ⟨leftBase s, bufferBytes⟩)
      (ByteEquality.X86_64.snapshot s.mem (rightRegion s)))

def clearResult (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rcx 0

def jobMemory (s : Cpu) : Mem :=
  let m := clearResult s
  let j := job s
  let m := m.writeSize .q j 136
  let m := m.writeSize .q (j + BitVec.ofNat 64 8) (header s)
  let m := m.writeSize .q (j + BitVec.ofNat 64 16) (count s)
  let m := m.writeSize .q (j + BitVec.ofNat 64 24) 0
  let m := m.writeSize .q (j + BitVec.ofNat 64 32) (held s - header s)
  m.writeSize .q (j + BitVec.ofNat 64 40) (count s)

def callMemory (base : Val) (s : Cpu) : Mem :=
  (jobMemory s).writeSize .q (callStack s) (resume base)

def calleeInput (base : Val) (s : Cpu) : Cpu :=
  { s with
    regs := {s.regs with rdi := job s, rsi := leftBase s, rdx := s.regs.rsi, rsp := callStack s}
    rip := callee base
    mem := callMemory base s }

def wrapperObserve (base : Val) (s : Cpu) (i : Nat) : Observation :=
  let pc := site base i
  let width := instructions[i]!.len
  match i with
  | 1 => ⟨pc, width, some (s.regs.rdx, 8), none⟩
  | 2 => ⟨pc, width, none, some (s.regs.rcx, 8)⟩
  | 5 => ⟨pc, width, some (s.regs.rdi + 16, 8), none⟩
  | 6 => ⟨pc, width, some (s.regs.rdi + 8, 8), none⟩
  | 8 => ⟨pc, width, none, some (job s, 8)⟩
  | 9 => ⟨pc, width, none, some (job s + 8, 8)⟩
  | 10 => ⟨pc, width, none, some (job s + 16, 8)⟩
  | 11 => ⟨pc, width, none, some (job s + 24, 8)⟩
  | 12 => ⟨pc, width, none, some (job s + 32, 8)⟩
  | 13 => ⟨pc, width, none, some (job s + 40, 8)⟩
  | 17 => ⟨pc, width, none, some (callStack s, 8)⟩
  | 20 => ⟨pc, width, some (s.regs.rsp, 8), none⟩
  | _ => ⟨pc, width, none, none⟩

def trace (base : Val) (s : Cpu) : List Observation :=
  let observe := wrapperObserve base s
  (List.range 5).map observe ++
  (if (count s).toNat ≤ maximumComparedBytes then
    (List.range' 5 13).map observe ++
      ByteComparison.X86_64.trace (callee base) (calleeInput base s)
  else []) ++ [observe 18, observe 19, observe 20]

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8)⟩
  | _ => VarintPut.X86_64.observe s i

inductive LocalStep (base : Val) : Cpu → Cpu → Observation → Prop where
  | site {s : Cpu} (i : Fin 21) (live : s.ms = none) (pc : s.rip = site base i.val)
      (fetched : fetch base s = some instructions[i.val]!) :
    LocalStep base s (step instructions[i.val]! s) (observe s instructions[i.val]!)

inductive Step (base : Val) : Cpu → Cpu → Observation → Prop where
  | wrapper : LocalStep base s t o → Step base s t o
  | compare : ByteComparison.X86_64.ObservedStep (callee base) o s t → Step base s t o

inductive Run (base : Val) : List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : Run base [] s s
  | next : Step base s t o → Run base obs t u → Run base (o :: obs) s u

abbrev Event := Observation

def CodeSafe (base addr : Val) : Prop :=
  ¬ Span base image.length addr ∧ ByteComparison.X86_64.SparesCode (callee base) (addr, 0)

def EventSafe (e : Event) (a : Val) : Prop := ByteEquality.X86_64.Spares (a, 0) e

inductive Interleaves (base : Val) :
    Cpu → List Event → List (List (Val × BitVec 8)) → Cpu → Prop where
  | done (s : Cpu) (before : List (Val × BitVec 8)) :
      Interleaves base s [] [before] (applyStateWrites s before)
  | cpu : Step base (applyStateWrites s before) u e →
      Interleaves base u events rest t →
      Interleaves base s (e :: events) (before :: rest) t

def Saved (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

def Granted (s : Cpu) (a : Access) : Prop :=
  Fits (frame s) a ∨
  if a.1 then Fits (resultRegion s) a else
    Fits (recordRegion s) a ∨ Fits (countRegion s) a ∨ Fits (rightRegion s) a

structure SamePublic (s t : Cpu) : Prop where
  record : s.regs.rdi = t.regs.rdi
  input : s.regs.rsi = t.regs.rsi
  length : s.regs.rdx = t.regs.rdx
  output : s.regs.rcx = t.regs.rcx
  stack : s.regs.rsp = t.regs.rsp
  countEq : count s = count t
  header : (count s).toNat ≤ maximumComparedBytes → header s = header t
  held : (count s).toNat ≤ maximumComparedBytes → held s = held t

end Libp2p.MsIs.X86_64
