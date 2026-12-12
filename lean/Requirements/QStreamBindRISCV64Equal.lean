import Models.QStreamBindRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.QStreamBind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : Boundary c p s
  loaded : ImageMapped (p.view s) c.base
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  link : s.regs.get? .x1 = some c.stop
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  returnExecutable : p.executable c.stop

def callTrace (c : Call) : List Observation := (path c).map (expectedEvent c)

def Run (c : Call) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (callTrace c) final

def Writable (c : Call) (direction : Bool) (address : Address) (size : Nat) : Prop :=
  direction = true ∧ ((address = c.handleAddress ∧ size = 8) ∨
    (c.binding.key < c.binding.geometry.count ∧ address = c.mapAddress ∧ size = 4))

def ByteWritten (c : Call) (p : Placement) (a : Address) : Prop :=
  (∃ i < 8, a = p.physical c.handleAddress + BitVec.ofNat 64 i) ∨
  (c.binding.key < c.binding.geometry.count ∧
    ∃ i < 4, a = p.physical c.mapAddress + BitVec.ofNat 64 i)

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ final.mem = (resultState c p s).mem ∧
    final.regs.get? .x10 = some 0#64

def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ RAMFrame p.ordinary s final ∧
    (∀ a, ¬ ByteWritten c p a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    ∀ event ∈ callTrace c, ∀ direction address size, event.data = some (direction, address, size) →
      (direction = false ∧ Readable c address size) ∨ Writable c direction address size

def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ t other, FirstReturn c.base c.stop s other t → t = final ∧ other = callTrace c

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ slots : List (List (Address × BitVec 8)), slots.length = (callTrace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c s serial ∧ serial.mem = (resultState c p s).mem ∧
      serial.regs.get? .x10 = some 0#64 ∧
      Interleaves c.base c.stop (PeerSafe c p) s (callTrace c) (applyPeerWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ c d p q s t, Entry c p s → Entry d q t →
  c.base = d.base → c.state = d.state → c.input = d.input →
  c.binding.geometry.start = d.binding.geometry.start →
  c.binding.geometry.count = d.binding.geometry.count →
  c.binding.map = d.binding.map → c.binding.index = d.binding.index → c.binding.key = d.binding.key →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ callTrace c = callTrace d

def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ final.mem = (resultState c p s).mem ∧
    final.regs.get? .x10 = some 0#64 ∧ Kept s final

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SUB)
  | .BTYPE (_, _, _, .BGEU) | .ITYPE (_, _, _, .ADDI) | .UTYPE (_, _, .LUI)
  | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI)
  | .MUL (_, _, _, ⟨.Low, .Signed, .Signed⟩) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  ∀ c p s, Entry c p s → ∃ final, Run c s final ∧
    (callTrace c).length = if c.binding.writesMap then 21 else 10

def EffectsClaim : Prop := ∀ c p s, Entry c p s →
  ∃ final, Run c s final ∧ final.tags = s.tags ∧ final.sailOutput = s.sailOutput ∧
    final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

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

end Libp2p.QStreamBind.RISCV64
