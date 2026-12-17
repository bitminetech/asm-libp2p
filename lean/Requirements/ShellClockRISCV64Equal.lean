import Models.ShellClockRISCV64Calls
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)

def Out (p : Placement) (state : Address) (q : Samples) (t : Machine) :=
  t.regs.get? .x10 = some (status (linuxTick q)) ∧
    ∀ x, linuxTick q = some x → resultAt p state x t

abbrev Post := Placement → Machine → Address → Address → Samples → Machine → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ p s base state stop q, Boundary p s base state stop →
    let safe := PeerSafe p base state stop
    ∃ u0, Segment base stop safe s (go0Trace base) u0 ∧ Ready base state u0 4 ∧
      ∀ v0, Reply p base state u0 v0 q 4 →
        if q.first = 0 then
          ∃ u1, Segment base stop safe v0 (go1Trace base state) u1 ∧ Ready base state u1 19 ∧
            ∀ v1, Reply p base state u1 v1 q 19 →
              if q.second = 0 then
                ∃ u2, Segment base stop safe v1 (go2Trace base state) u2 ∧ Ready base state u2 27 ∧
                  ∀ v2, Reply p base state u2 v2 q 27 →
                    if q.entropy = 32 then
                      ∃ t, Segment base stop safe v2 (okTrace base) t ∧
                        post p s state stop q t ((go0Trace base).length + 1 + (go1Trace base state).length +
                          1 + (go2Trace base state).length + 1 + (okTrace base).length)
                    else
                      ∃ t, Segment base stop safe v2 (err2Trace base) t ∧
                        post p s state stop q t ((go0Trace base).length + 1 + (go1Trace base state).length +
                          1 + (go2Trace base state).length + 1 + (err2Trace base).length)
              else
                ∃ t, Segment base stop safe v1 (err1Trace base) t ∧
                  post p s state stop q t ((go0Trace base).length + 1 + (go1Trace base state).length +
                    1 + (err1Trace base).length)
        else
          ∃ t, Segment base stop safe v0 (err0Trace base) t ∧
            post p s state stop q t ((go0Trace base).length + 1 + (err0Trace base).length)

def ReferenceClaim := Results (fun p _ state _ q t _ => Out p state q t)
def ABIClaim := Results (fun p s _ stop _ t _ => t.regs.get? .PC = some stop ∧ Stable p s t)
def MemoryClaim := Results (fun p s state _ _ t _ => Frame p state s t ∧ RAMFrame p.ordinary s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ n => n ≤ 32)
def EffectsClaim := Results (fun p s state stop q t _ =>
  Stable p s t ∧ t.regs.get? .PC = some stop ∧ Out p state q t ∧ Frame p state s t)

def path (base state : Address) (q : Samples) : List Observation :=
  go0Trace base ++ (if q.first = 0 then
    go1Trace base state ++ (if q.second = 0 then
      go2Trace base state ++ (if q.entropy = 32 then okTrace base else err2Trace base)
      else err1Trace base) else err0Trace base)

def PublicTraceClaim : Prop :=
  Results (fun _ _ state _ q _ _ => ∀ base bytes,
    path base state {q with bytes := bytes} = path base state q ∧
    status (linuxTick {q with bytes := bytes}) = status (linuxTick q))

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .DIV (_,_,_,true) | .MUL (_,_,_,_) | .RTYPE (_,_,_,.ADD)
  | .ECALL () | .ITYPE (_,_,_,.ADDI) | .JALR (0, .Regidx 1, .Regidx 0) => true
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

end Libp2p.ShellClock.RISCV64
