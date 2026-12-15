import Models.AllocSlotRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def expected (p : Placement) (s : Machine) (query out : Address) (q : Request) :=
  reference (store p) query out q s

def Run (s final : Machine) (base state query out stop : Address)
    (q : Request) : Prop :=
  FirstReturn base stop s (publicTrace base state query out q) final

def OutputMatches (p : Placement) (s final : Machine) (query out : Address) (q : Request) : Prop :=
  ∀ a, Owned q query out a → (p.view final).byteAt a = (p.view (expected p s query out q)).byteAt a

def ReferenceClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = (expected p s query out q).mem ∧
    q.heads.length ≤ capacity

def ABIClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (∀ byte : Address, (∀ a, Owned q query out a → byte ≠ p.physical a) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ publicTrace base state query out q, ∀ a n, event.data = some (a,n) →
      (Borrowed q state query a n ∧ (Span ⟨state,24⟩ a n ∨ Span ⟨query,q.offset + extent q⟩ a n)) ∨
      (n = 8 ∧ Writable q query out a ∧ (Span ⟨query,q.offset + extent q⟩ a n ∨ Span ⟨out,8⟩ a n))

def TerminationClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (publicTrace base state query out q).length ≤ 11 * q.heads.length + 1270 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = publicTrace base state query out q) ∧
    ∀ event ∈ publicTrace base state query out q, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (publicTrace base state query out q).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query out stop q w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query out stop q)
    s (publicTrace base state query out q) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p s final query out q

def PublicTraceClaim : Prop := ∀ p s t base state query out stop q r,
  Boundary p s base state query out stop q →
  Boundary p t base state query out stop r → SameLayout q r →
  ∃ left right, Run s left base state query out stop q ∧
    Run t right base state query out stop r ∧
    ∀ a b, FirstReturn base stop s a left → FirstReturn base stop t b right → a = b

def DisclosureClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (expected p s query out q).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .SHIFTIOP (32,_,_,.SRLI) | .SHIFTIOP (32,_,_,.SLLI)
  | .LOAD (_,_,_,true,1) | .BTYPE (_,_,_,.BNE) | .RTYPE (_,_,_,.XOR) | .RTYPE (_,_,_,.OR)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .RTYPE (_,_,_,.ADD) | .BTYPE (_,_,_,.BEQ)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (publicTrace base state query out q).length ≤ 11 * q.heads.length + 1270

def EffectsClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ Stable p s final ∧
    final.mem = (expected p s query out q).mem

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.AllocSlot.RISCV64
