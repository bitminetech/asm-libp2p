import Models.McSentX86_64Contract
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.McSent.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

def InState (s : Cpu) (bytes : Nat) (a : Val) : Prop := Contains (entryAddr s) bytes a
def InInput (s : Cpu) (a : Val) : Prop := Contains (queryAddr s) queryBytes a
def InStack (s : Cpu) (a : Val) : Prop := Contains s.regs.rsp 8 a
def InOutput (s : Cpu) (a : Val) : Prop := Contains (outAddr s) 8 a
def WriteAllowed (s : Cpu) (a : Val) : Prop :=
  InOutput s a ∨ (sends s ∧ Contains (slotAddr s) 8 a)
def Protected (base : Val) (s : Cpu) (bytes : Nat) (a : Val) : Prop :=
  Contains base image.length a ∨ InState s bytes a ∨ InInput s a ∨ InStack s a ∨ InOutput s a

def Run (base : Val) (s final : Cpu) : Prop := Retires base (callTrace base s) s final

def clobbered : List GPR := [.rax,.rcx,.rdx,.rsi,.r8,.r9,.r10,.r11,.rsp]

def ReferenceClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧
    final.mem.readSize .q (outAddr s) = outValue s

def ABIClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ final.rip = returned s ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ clobbered → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ final.mem = finalMemory s ∧
    (∀ event ∈ callTrace base s, ∀ direction p n, (direction, p, n) ∈ event.2 →
      ∀ i : Fin n, InState s bytes (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
        InStack s (p + BitVec.ofNat 64 i.val) ∨ InOutput s (p + BitVec.ofNat 64 i.val)) ∧
    (∀ a, ¬WriteAllowed s a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ Runs base (path s).length s final ∧ final.rip = returned s ∧
    (∀ other, Runs base (path s).length s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ returned s)

def ConcurrencyClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬Protected base s bytes w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = finalMemory s ∧ serial.regs.rax = 0#64 ∧
      ∃ final, Interleaves base (callTrace base s) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t bytes peers, Entry base s bytes peers → Entry base t bytes peers →
  entryAddr s = entryAddr t → queryAddr s = queryAddr t → outAddr s = outAddr t →
  s.regs.rsp = t.regs.rsp → peerSlot s = peerSlot t → (sends s ↔ sends t) →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ final.mem = finalMemory s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .bin .cmp .q _ _ | .bin .and .q _ _ | .bin .add .q _ _
  | .jcc .ae _ | .cmov .ae .q _ _ | .shift .shr .q _ _ | .shift .shl .q _ _
  | .bin .xor .d _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s bytes peers, Entry base s bytes peers →
    ∃ final, Run base s final ∧ Runs base (path s).length s final ∧
      (callTrace base s).length = (if sends s then 25 else 20)

def EffectsClaim : Prop := ∀ base s bytes peers, Entry base s bytes peers →
  ∃ final, Run base s final ∧ final.ms = none ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.McSent.X86_64
