import Models.OutDropX86_64
import Requirements.CopyX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintPut.X86_64 (Observation)

abbrev input (s : Cpu) := s.regs.rdi
abbrev state (s : Cpu) := s.regs.rsi
def length (s : Cpu) : Nat := (s.mem.readSize .q (state s)).toNat
def count (s : Cpu) : Nat := (s.mem.readSize .q (input s)).toNat
def frame (s : Cpu) : Val := s.regs.rsp - 80#64
def slot (s : Cpu) (i : Nat) : Val := frame s + BitVec.ofNat 64 (8*i)
def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!
def bytes (s : Cpu) : Bytes := fun i =>
  UInt8.ofBitVec (s.mem.read (state s + 8#64 + BitVec.ofNat 64 i))

def savedWord (s : Cpu) (i : Fin 10) : Val :=
  match i.val with
  | 1 => 1
  | 3 => 768
  | 4 => s.mem.readSize .q (input s)
  | 6 | 9 => BitVec.ofNat 64 (length s - count s)
  | 8 => state s
  | _ => 0

def savedWords : List (Fin 10) := [8, 9, 1, 2, 3, 4, 5, 6]

def savedFrame (base : Val) (s : Cpu) : Mem :=
  let writes := savedWords.foldl (fun m i => m.writeSize .q (slot s i.val) (savedWord s i)) s.mem
  writes.writeSize .q (frame s) (resume base)

def calleeState (base : Val) (s : Cpu) : Cpu :=
  let pre := { s with regs := {
    s.regs with
      r8 := s.mem.readSize .q (input s)
      r9 := s.mem.readSize .q (state s) } }
  let subtracted := step ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩ pre
  { s with
    rip := callee base
    flags := subtracted.flags
    mem := savedFrame base s
    regs := {
      s.regs with
        rdi := slot s 1
        rsi := slot s 7
        rdx := state s + 8#64
        rsp := frame s
        r8 := pre.regs.r8
        r9 := subtracted.regs.r9 } }

structure Entry (base : Val) (s : Cpu) : Prop where
  wrapperImage : HasImage base s.mem
  copyImage : Copy.X86_64.ImageLoaded (callee base) s.mem
  pc : s.rip = base
  running : s.ms = none
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackFits : 80 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  countAlign : (input s).toNat % 8 = 0
  stateAlign : (state s).toNat % 8 = 0
  countFits : (input s).toNat + 8 ≤ 2^64
  stateFits : (state s).toNat + 8 + capacity < 2^64
  descriptorFits : (slot s 1).toNat + 48 < 2^64
  inputCanonical : ∀ i : Fin 8, canonical (input s + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin (8 + capacity), canonical (state s + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 88, canonical (frame s + BitVec.ofNat 64 i.val) = true
  codeCanonical : ∀ i : Fin image.length, canonical (base + BitVec.ofNat 64 i.val) = true
  copyCanonical : ∀ i : Copy.X86_64.Site, canonical (Copy.X86_64.sitePC (callee base) i) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputState : Disjoint (input s) 8 (state s) (8 + capacity)
  stateFrame : Disjoint (state s) (8 + capacity) (frame s) 88
  inputFrame : Disjoint (input s) 8 (frame s) 88
  wrapperFrame : Disjoint base image.length (frame s) 88
  copyFrame : Disjoint (callee base) Copy.X86_64.image.length (frame s) 88
  stateWrapper : Disjoint (state s) (8 + capacity) base image.length
  stateCopy : Disjoint (state s) (8 + capacity) (callee base) Copy.X86_64.image.length
  codeSeparate : Disjoint base image.length (callee base) Copy.X86_64.image.length
  callerReturn : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (callee base) Copy.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | _ => VarintPut.X86_64.observe s i

inductive Step (base : Val) : Cpu → Cpu → Observation → Prop
  | wrapper {s : Cpu} (i : Fin 29) (pc : s.rip = site base i.val)
      (running : s.ms = none)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (step instructions[i.val]! s) (observe s instructions[i.val]!)
  | copy {s : Cpu} (i : Copy.X86_64.Site)
      (pc : s.rip = Copy.X86_64.sitePC (callee base) i)
      (running : s.ms = none)
      (fetched : Copy.X86_64.fetch (callee base) s = some Copy.X86_64.instructions[i.val]!) :
      Step base s (step Copy.X86_64.instructions[i.val]! s)
        (VarintPut.X86_64.observe s Copy.X86_64.instructions[i.val]!)

inductive Retires (base : Val) : List Observation → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t e → Retires base es t u → Retires base (e :: es) s u

abbrev Peer := Copy.X86_64.Peer

inductive Interleaves (base : Val) : List Observation → List (List Peer) → Cpu → Cpu → Prop
  | done (s : Cpu) (tail : List Peer) :
      Interleaves base [] [tail] s (Copy.X86_64.applyPeers s tail)
  | next : Step base (Copy.X86_64.applyPeers s here) t e →
      Interleaves base rest slots t final → Interleaves base (e :: rest) (here :: slots) s final

def wrapperEvent (base : Val) (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (input s, 8)
    | 1 => some (state s, 8)
    | 22 => some (slot s 8, 8)
    | 23 => some (slot s 9, 8)
    | 26 | 28 => some (s.regs.rsp, 8)
    | _ => none
  let write := match i with
    | 8 => some (slot s 8, 8)
    | 9 => some (slot s 9, 8)
    | 10 => some (slot s 1, 8)
    | 11 => some (slot s 2, 8)
    | 12 => some (slot s 3, 8)
    | 13 => some (slot s 4, 8)
    | 14 => some (slot s 5, 8)
    | 15 => some (slot s 6, 8)
    | 19 => some (frame s, 8)
    | 24 => some (state s, 8)
    | _ => none
  ⟨site base i, instructions[i]!.len, read, write⟩

def trace (base : Val) (s : Cpu) : List Observation :=
  let edge := wrapperEvent base s
  if capacity < length s then [0, 1, 2, 3, 27, 28].map edge
  else if length s < count s then [0, 1, 2, 3, 4, 5, 27, 28].map edge
  else (List.range 20).map edge ++ Copy.X86_64.Trace (calleeState base s) ++
    [20, 21, 22, 23, 24, 25, 26].map edge

end Libp2p.OutDrop.X86_64
