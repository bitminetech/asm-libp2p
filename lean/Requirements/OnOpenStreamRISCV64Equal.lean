import Models.OnOpenStreamRISCV64Contract

noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .MUL _ | .JALR _ | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ)
  | .SHIFTIOP (_,_,_,.SRLI) | .BTYPE (_,_,_,.BNE) => true
  | _ => false


local instance reqPlaced : Peer.RISCV64.Placement := peerPlacement

def Safe (c : Call) : Block → Prop
  | .code os => Permitted c os
  | .lookup => ∀ p s t, Piece c p s t .lookup →
      ∀ e ∈ Peer.RISCV64.trace c.lookup p s, ∀ a width, (e.exposed c.lookup).data = some (a, width) →
        (width = 8 ∧ (c.lookup.readable a ∨ c.lookup.frameWord a ∨ a = c.lookup.output)) ∨
          (width = 4 ∧ a = c.lookup.gateAddress ∧ c.lookup.raw ≠ 0 ∧ Span c.lookup.state a 4)
  | .allocate => HeapAlloc.RISCV64.Safe c.allocate
  | .copy => ∀ p s t, Piece c p s t .copy →
      ∀ a ∈ Copy.RISCV64.callAccess (Copy.RISCV64.readCopyJob p s c.jobPtr) c.jobPtr c.src c.dst,
        Copy.RISCV64.AccessWithin c.loans ⟨c.dst,bytes c.q⟩ a
  | .attempt => ∀ k ∈ StreamOpen.RISCV64.route c.attempt, StreamOpen.RISCV64.Safe c.attempt k
  | .notify => ∀ event ∈ ShellEvent.RISCV64.publicTrace c.notify c.actions (c.frame+72) (action c.q),
      ∀ a n, event.data = some (a,n) →
        (ShellEvent.RISCV64.Borrowed c.actions (c.frame+72) a n ∧
          (Span c.actionMem a n ∨ Span ⟨c.frame+72,16⟩ a n)) ∨
        (ShellEvent.Fits (action c.q) ∧ ShellEvent.Target c.actions (action c.q) a ∧ n = 8 ∧ Span c.actionMem a n)

def Bounded (c : Call) : Block → Prop
  | .code xs => xs.length ≤ 91
  | .lookup => ∀ p s t, Piece c p s t .lookup → (Peer.RISCV64.trace c.lookup p s).length ≤ 50
  | .allocate => (HeapAlloc.RISCV64.events c.allocate).length ≤ 2600
  | .copy => ∀ p s t, Piece c p s t .copy →
      (Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob p s c.jobPtr) c.src c.dst).length ≤ 31 + 7 * bytes c.q
  | .attempt => ((StreamOpen.RISCV64.route c.attempt).map (StreamOpen.RISCV64.cost c.attempt)).sum ≤
      ((StreamOpen.RISCV64.route c.attempt).map (StreamOpen.RISCV64.budget c.attempt)).sum
  | .notify => (ShellEvent.RISCV64.publicTrace c.notify c.actions (c.frame+72) (action c.q)).length ≤ 27

def changeBytes (c : Call) (payload : List Byte) :=
  {c with q := {c.q with stream := (StreamOpen.RISCV64.changeBytes c.attempt payload).q}}

def PublicTraceClaim : Prop := ∀ c p s t payload,
  Boundary c p s → Boundary (changeBytes c payload) p t → c.q.stream.offer.bytes.length = payload.length →
  let d := changeBytes c payload
  ∃ x y, Run c p s x ∧ Run d p t y ∧ route c = route d ∧
    (∀ a b x y, Piece c p a x .lookup → Piece d p b y .lookup →
      Peer.RISCV64.trace c.lookup p a = Peer.RISCV64.trace d.lookup p b) ∧
    HeapAlloc.RISCV64.events c.allocate = HeapAlloc.RISCV64.events d.allocate ∧
    (∀ a b x y, Piece c p a x .copy → Piece d p b y .copy →
      let j := Copy.RISCV64.readCopyJob p a c.jobPtr
      let k := Copy.RISCV64.readCopyJob p b d.jobPtr
      Copy.RISCV64.callTrace j c.src c.dst = Copy.RISCV64.callTrace k d.src d.dst ∧
      Copy.RISCV64.callAccess j c.jobPtr c.src c.dst = Copy.RISCV64.callAccess k d.jobPtr d.src d.dst) ∧
    ShellEvent.RISCV64.publicTrace c.notify c.actions (c.frame+72) (action c.q) =
      ShellEvent.RISCV64.publicTrace d.notify d.actions (d.frame+72) (action d.q) ∧
    (.attempt ∈ route c →
    StreamOpen.RISCV64.route c.attempt = StreamOpen.RISCV64.route d.attempt ∧
    StreamNew.RISCV64.stages c.attempt.alloc = StreamNew.RISCV64.stages d.attempt.alloc ∧
    StreamNew.RISCV64.lookupTrace c.attempt.alloc = StreamNew.RISCV64.lookupTrace d.attempt.alloc ∧
    StreamMsOut.RISCV64.events c.attempt.greet = StreamMsOut.RISCV64.events d.attempt.greet ∧
    (.offer ∈ StreamOpen.RISCV64.route c.attempt → StreamPropose.RISCV64.events c.attempt.offer = StreamPropose.RISCV64.events d.attempt.offer) ∧
    c.attempt.dispose = d.attempt.dispose ∧ c.attempt.drop = d.attempt.drop)

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Correct c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ (∀ k ∈ route c, Safe c k) ∧
    Discv5.Baseline.Equal Peer.RISCV64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.RISCV64.requirements ∧
    Discv5.Baseline.Equal Copy.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamOpen.RISCV64.requirements ∧
    Discv5.Baseline.Equal ActionReserve.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => (route c).length ≤ 18 ∧ (∀ k ∈ route c, Bounded c k) ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    Peer.RISCV64.requirements.timing ∧
    HeapAlloc.RISCV64.requirements.timing ∧
    Copy.RISCV64.requirements.timing ∧
    StreamOpen.RISCV64.requirements.timing ∧
    ActionReserve.RISCV64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnOpenStream.RISCV64
