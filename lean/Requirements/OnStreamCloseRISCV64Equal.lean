import Models.OnStreamCloseRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.OnStreamClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def expected (p : Placement) (s : Machine) (out : Address) (q : Request) :=
  if hit q then store p s out (pending q) else s

def Run (s final : Machine) (base state query _out stop : Address)
    (q : Request) : Prop :=
  FirstReturn base stop s (publicTrace base state query q) final

def OutputMatches (p : Placement) (s final : Machine) (out : Address) (q : Request) : Prop :=
  ∀ i < 8, (p.view final).byteAt (out + BitVec.ofNat 64 i) =
    (p.view (expected p s out q)).byteAt (out + BitVec.ofNat 64 i)

def ReferenceClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = (expected p s out q).mem ∧
    Outcome q

def ABIClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (∀ byte : Address, (∀ i < 8, byte ≠ p.physical (out + BitVec.ofNat 64 i)) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ publicTrace base state query q, ∀ a n, event.data = some (a,n) →
      (Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,24⟩ a n)) ∨
      ((a = out ∧ n = 8) ∧ Span ⟨state,q.extent⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (publicTrace base state query q).length ≤ 27 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = publicTrace base state query q) ∧
    ∀ event ∈ publicTrace base state query q, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (publicTrace base state query q).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query out stop q w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query out stop q)
    s (publicTrace base state query q) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p s final out q

def PublicTraceClaim : Prop := ∀ p s t base state query out stop q r,
  Boundary p s base state query out stop q →
  Boundary p t base state query out stop r → SameLayout q r →
  ∃ left right, Run s left base state query out stop q ∧
    Run t right base state query out stop r ∧
    ∀ a b, FirstReturn base stop s a left → FirstReturn base stop t b right → a = b

def DisclosureClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (expected p s out q).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .MUL _ | .SHIFTIOP (_,_,_,.SRLI) | .ITYPE (_,_,_,.ANDI) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .BTYPE (_,_,_,.BGEU) | .ITYPE (_,_,_,.ORI) | .SHIFTIOP (_,_,_,.SLLI) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧
    (publicTrace base state query q).length ≤ 27

def EffectsClaim : Prop := ∀ p s base state query out stop q,
  Boundary p s base state query out stop q →
  ∃ final, Run s final base state query out stop q ∧ Stable p s final ∧
    final.mem = (expected p s out q).mem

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

end Libp2p.OnStreamClose.RISCV64
