import Models.QEventX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.QEvent.X86_64
open X86

abbrev Addr := Val

def inputAddr (s : Cpu) : Addr := s.regs.rsi
def outputAddr (s : Cpu) : Addr := s.regs.rdx
def stateAddr (s : Cpu) (offset : Nat) : Addr := s.regs.rdi + BitVec.ofNat 64 offset

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

def appendAddress (s : Cpu) (q : Reservation) : Addr := stateAddr s q.offset

def Footprint (s : Cpu) (q : Reservation) (p : Addr) : Prop :=
  ∃ i < q.header.size.toNat, p = stateAddr s i

structure Entry (base : Addr) (s : Cpu) (q : Reservation) : Prop where
  layout : q.Layout
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateSpan : s.regs.rdi.toNat + q.header.size.toNat ≤ 2^64
  inputSpan : (inputAddr s).toNat + 16 ≤ 2^64
  outputSpan : (outputAddr s).toNat + 8 ≤ 2^64
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : (inputAddr s).toNat % 8 = 0
  outputAligned : (outputAddr s).toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  fullCanonical : canonical (base + 63#64) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off
  stateCode : SpanApart s.regs.rdi q.header.size.toNat base image.length
  stateInput : SpanApart s.regs.rdi q.header.size.toNat (inputAddr s) 16
  stateStack : SpanApart s.regs.rdi q.header.size.toNat s.regs.rsp 8
  outputState : SpanApart (outputAddr s) 8 s.regs.rdi q.header.size.toNat
  outputInput : SpanApart (outputAddr s) 8 (inputAddr s) 16
  outputStack : SpanApart (outputAddr s) 8 s.regs.rsp 8
  outputCode : SpanApart (outputAddr s) 8 base image.length
  stateCanonical : ∀ i < q.header.size.toNat, canonical (stateAddr s i) = true
  inputCanonical : ∀ i : Fin 16, canonical (inputAddr s + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (outputAddr s + BitVec.ofNat 64 i.val) = true
  kindWord : s.mem.readSize .q (inputAddr s) = q.request.kind
  requestWord : s.mem.readSize .q (inputAddr s + 8) = q.request.size
  sizeWord : s.mem.readSize .q (stateAddr s 0) = q.header.size
  countWord : s.mem.readSize .q (stateAddr s 16) = q.header.count

def applyChange (m : Mem) (s : Cpu) (q : Reservation) (c : Change) : Mem :=
  let count := m.writeSize .q (stateAddr s 16) (BitVec.ofNat 64 c.newCount)
  let last := count.writeSize .q (stateAddr s q.last) 0
  let sized := last.writeSize .q (stateAddr s c.offset) c.size
  let tagged := sized.writeSize .q (stateAddr s (c.offset + 8)) c.kind
  tagged.writeSize .q (outputAddr s) (BitVec.ofNat 64 c.offset)

def referenceMemory (s : Cpu) (q : Reservation) : Mem :=
  match reference q with
  | none => s.mem
  | some change => applyChange s.mem s q change

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (q : Reservation) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, inputAddr s, 8)]
    | 1 => [(false, inputAddr s + 8, 8)]
    | 2 => [(false, stateAddr s 0, 8)]
    | 3 => [(false, stateAddr s 16, 8)]
    | 11 => [(true, stateAddr s 16, 8)]
    | 12 => [(true, stateAddr s q.last, 8)]
    | 13 => [(true, appendAddress s q, 8)]
    | 14 => [(true, stateAddr s (q.offset + 8), 8)]
    | 15 => [(true, outputAddr s, 8)]
    | 17 | 19 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (op != .cmp) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (q : Reservation) : List Nat :=
  List.range 8 ++ (if q.enough then (List.range 10).map (· + 8) else [18, 19])

def callTrace (base : Val) (s : Cpu) (q : Reservation) : List Event :=
  (path q).map (eventAt base s q)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin (instructions).length) (running : s.ms = none)
      (fetched : fetch base s = some (instructions)[index.val]) :
      ObservedStep base s (step (instructions)[index.val] s) (observation s (instructions)[index.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace s t final} : ObservedStep base s t event →
      Retires base trace t final → Retires base (event :: trace) s final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace s t final} : ObservedStep base s t event →
      Interleaves base trace t final → Interleaves base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace {s with mem := s.mem.write address byte} final →
      Interleaves base trace s final

end Libp2p.QEvent.X86_64
