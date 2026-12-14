import Models.ShellLayoutRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellLayout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base input output stop : Address) : Prop where
  boundary : Boundary p s base input output stop
  loaded : ImageMapped (p.view s) base
  inputExtent : (⟨input, 16⟩ : Region).Valid
  outputExtent : (⟨output, 48⟩ : Region).Valid
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  arg : s.regs.get? .x10 = some input
  out : s.regs.get? .x11 = some output
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Prop) :=
  ∀ p s base input output stop, Entry p s base input output stop → claim p s base input output stop

def layoutWord (params : Params) (n : Nat) (k : Fin 6) : Address :=
  match k.val with
  | 0 => BitVec.ofNat 64 n
  | 1 => params.capacity
  | 2 => rounded params
  | 3 => stride params
  | 4 => pollOffset
  | _ => entriesOffset params

def writeLayout (p : Placement) (s : Machine) (output : Address) (params : Params) (n : Nat) : Machine :=
  let s := patchWord s (p.physical (fieldAt output 0)) (layoutWord params n 0)
  let s := patchWord s (p.physical (fieldAt output 1)) (layoutWord params n 1)
  let s := patchWord s (p.physical (fieldAt output 2)) (layoutWord params n 2)
  let s := patchWord s (p.physical (fieldAt output 3)) (layoutWord params n 3)
  let s := patchWord s (p.physical (fieldAt output 4)) (layoutWord params n 4)
  let s := patchWord s (p.physical (fieldAt output 5)) (layoutWord params n 5)
  s

def referenceMemory (p : Placement) (s : Machine) (input output : Address) :=
  match reference (callParams p s input) with
  | .invalidConfig => s.mem
  | .ok size => (writeLayout p s output (callParams p s input) size).mem

def Run (p : Placement) (s final : Machine) (base input output stop : Address) : Prop :=
  FirstReturn base stop s (publicTrace base input output (callParams p s input)) final

def OutputMatches (p : Placement) (s final : Machine) (input output : Address) : Prop :=
  match reference (callParams p s input) with
  | .invalidConfig => ∀ k : Fin 6, ∀ i < 8, (p.view final).byteAt (fieldAt output k + BitVec.ofNat 64 i) =
      (p.view s).byteAt (fieldAt output k + BitVec.ofNat 64 i)
  | .ok n => n < 2^64 ∧ n % 8 = 0 ∧ ∀ k : Fin 6, ∀ i < 8, (p.view final).byteAt (fieldAt output k + BitVec.ofNat 64 i) =
      ((layoutWord (callParams p s input) n k >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    final.regs.get? .x10 = some (reference (callParams p s input)).status ∧
    final.mem = referenceMemory p s input output ∧ OutputMatches p s final input output

def ABIClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    (∀ physical, (∀ k : Fin 6, ∀ i < 8, physical ≠ p.physical (fieldAt output k) + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    ∀ event ∈ publicTrace base input output (callParams p s input), ∀ addr, event.data = some addr →
      addr = input ∨ addr = input + 8#64 ∨ ∃ k : Fin 6, addr = fieldAt output k

def TerminationClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input output (callParams p s input)).length ≤ 27 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input output (callParams p s input)

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input output (callParams p s input)).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input output w.1) →
    ∃ serial, Run p s serial base input output stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input output) s
        (publicTrace base input output (callParams p s input)) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some (reference (callParams p s input)).status ∧
      OutputMatches p s final input output

def PublicTraceClaim : Prop := ∀ p q s t base input output stop,
  Entry p s base input output stop → Entry q t base input output stop →
  callParams p s input = callParams q t input →
  ∃ sf tf, Run p s sf base input output stop ∧ Run q t tf base input output stop ∧
    publicTrace base input output (callParams p s input) = publicTrace base input output (callParams q t input)

def DisclosureClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    final.regs.get? .x10 = some (reference (callParams p s input)).status ∧
    final.mem = referenceMemory p s input output ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations, including integer multiplication. Branch choices and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) | .UTYPE (_, _, .LUI) | .MUL _ => true
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) | .JALR _ => true
  | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BLTU) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input output stop => ∃ final, Run p s final base input output stop ∧
    (publicTrace base input output (callParams p s input)).length ≤ 27

def EffectsClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map (UInt8.ofNat ∘ BitVec.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.ShellLayout.RISCV64
