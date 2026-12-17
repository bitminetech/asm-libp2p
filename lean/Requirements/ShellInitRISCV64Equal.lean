import Models.ShellInitRISCV64Trace
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)


open ShellLayout (Params)
open VarintLength.RISCV64 (patchWord)

def paramsAt (p : Placement) (s : Machine) (state : Args) :=
  ShellLayout.RISCV64.callParams p s state.input

def expected (p : Placement) (q : Params) (state : Args) (v : Machine) :=
  if action q state.size = .initialize then
    initialMemory (fun m a x => patchWord m (p.physical a) x) q v state.ctx
  else v

def Output (p : Placement) (s : Machine) (state : Args) (v t : Machine) :=
  let q := paramsAt p s state
  (∀ a : Address, ¬InRange p state.frame 64 a → v.mem[a.toNat]? = s.mem[a.toNat]?) ∧
  t.regs.get? .x10 = some (result q state.size 0 none).status ∧
  t.mem = (expected p q state v).mem

def Frame (p : Placement) (state : Args) (s t : Machine) :=
  (∀ a : Address, ¬owned p state a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧ RAMFrame p.ordinary s t

def Preserved (p : Placement) (s : Machine) (state : Args) (stop : Address) (t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some stop ∧
  t.regs.get? .x1 = some stop ∧ t.regs.get? .x2 = some state.sp

abbrev Post := Placement → Machine → Address → Args → Address → Machine → Machine → Prop

def Results (post : Post) : Prop :=
  ∀ p s base state stop, Boundary p s base state stop →
    let q := paramsAt p s state
    let safe := PeerSafe p base state stop
    ∃ u v t, Segment base stop safe s (enterTrace base state) u ∧
      ShellLayout.RISCV64.Entry p u (layoutBase base) state.input state.frame (resume base) ∧
      ShellLayout.RISCV64.ClosedExecution (layoutBase base) (resume base)
        (ShellLayout.RISCV64.PeerSafe p (layoutBase base) state.input state.frame)
        u (layoutTrace base state q) v ∧
      Segment base stop safe v (route base state q ++ leaveTrace base state) t ∧
      post p s base state stop v t

def ReferenceClaim := Results (fun p s _ state _ v t => Output p s state v t)
def ABIClaim := Results (fun p s _ state stop _ t => Preserved p s state stop t)
def MemoryClaim := Results (fun p s _ state _ _ t => Frame p state s t)
def TerminationClaim := Results (fun p s base state _ _ _ =>
  cost base state (paramsAt p s state) ≤ 393420)
def EffectsClaim := Results (fun p s _ state stop v t =>
  Preserved p s state stop t ∧ Frame p state s t ∧ Output p s state v t)
def PublicTraceClaim := Results (fun p s base state _ _ _ =>
  ∀ y, paramsAt p y state = paramsAt p s state →
    layoutTrace base state (paramsAt p y state) = layoutTrace base state (paramsAt p s state) ∧
    route base state (paramsAt p y state) = route base state (paramsAt p s state))

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .JAL (_, .Regidx 1) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim ∧ Discv5.Baseline.Equal ShellLayout.RISCV64.requirements

end Libp2p.ShellInit.RISCV64
