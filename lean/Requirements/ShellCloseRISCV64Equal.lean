import Models.ShellCloseRISCV64Trace
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

def expected (p : Placement) (s : Machine) (state : Args) :=
  closed (fun m a x => patchWord m (p.physical a) x) s state.ctx state.stride state.entries state.capacity

def Output (p : Placement) (s : Machine) (state : Args) (t : Machine) :=
  t.regs.get? .x10 = some 0#64 ∧
    ∀ a : Address, ¬InRange p state.frame 64 a → t.mem[a.toNat]? = (expected p s state).mem[a.toNat]?

def steps (p : Placement) (s : Machine) (base : Word) (q : Args) :=
  (enterTrace base q).length + cost base q (fixedPlan p s base q) + (switchTrace base q).length +
  cost base q (dynamicPlan p s base q) + (doneTrace base q).length + (leaveTrace base q).length

def Order (p : Placement) (s : Machine) (base : Word) (q : Args) :=
  calls (fixedPlan p s base q ++ dynamicPlan p s base q) = released (descriptors p s q) ∧
    (calls (fixedPlan p s base q ++ dynamicPlan p s base q)).Nodup

def Frame (p : Placement) (state : Args) (s t : Machine) :=
  (∀ a : Address, ¬owned p state a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧ RAMFrame p.ordinary s t

def Preserved (p : Placement) (s : Machine) (state : Args) (stop : Address) (t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some stop ∧
  t.regs.get? .x1 = some stop ∧ t.regs.get? .x2 = some state.sp


abbrev Post := Placement → Machine → Address → Args → Address → Machine → Prop

def Results (post : Post) : Prop :=
  ∀ p s base state stop, Boundary p s base state stop →
    Walk p base state stop (fun x first =>
      Walk p base state stop (fun y last =>
        ∃ t, Segment base stop (PeerSafe p base state stop) y
          (last ++ (doneTrace base state ++ leaveTrace base state)) t ∧ post p s base state stop t)
        (dynamicPlan p s base state) x (first ++ switchTrace base state))
      (fixedPlan p s base state) s (enterTrace base state)

def ReferenceClaim := Results (fun p s _ state _ t => Output p s state t)
def ABIClaim := Results (fun p s _ state stop t => Preserved p s state stop t)
def MemoryClaim := Results (fun p s _ state _ t => Frame p state s t)
def TerminationClaim := Results (fun p s base state _ _ => steps p s base state ≤ 1705000)
def EffectsClaim := Results (fun p s base state stop t =>
  Preserved p s state stop t ∧ Frame p state s t ∧ Output p s state t ∧ Order p s base state)
def PublicTraceClaim := Results (fun p s base state _ _ =>
  ∀ y, fixedSlots p y state = fixedSlots p s state → dynamicSlots p y state = dynamicSlots p s state →
    fixedPlan p y base state = fixedPlan p s base state ∧
    dynamicPlan p y base state = dynamicPlan p s base state)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BEQ) | .JAL (_, .Regidx 0) | .ECALL () | .RTYPE (_,_,_,.ADD)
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
  effects := EffectsClaim

end Libp2p.ShellClose.RISCV64
