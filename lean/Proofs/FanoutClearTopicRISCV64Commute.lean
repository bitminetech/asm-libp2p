import Proofs.FanoutClearTopicRISCV64Calls
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

abbrev Peer := Address × BitVec 8

def Commutes {α : Type} (op : SailM α) : Prop :=
  ∀ {s t : Machine} {v : α}, op.run s = .ok v t →
    ∀ writes : List Peer, op.run (applyPeerWrites s writes) = .ok v (applyPeerWrites t writes)

variable {α β : Type}

theorem Commutes.pureOp (v : α) : Commutes (pure v) := by
  intro s t x hx writes
  change (EStateM.Result.ok v s : EStateM.Result _ _ _) = .ok x t at hx
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj hx
  rfl

theorem Commutes.bindOp {m : SailM α} {f : α → SailM β}
    (hm : Commutes m) (hf : ∀ v, Commutes (f v)) : Commutes (m >>= f) := by
  have bindRun (s : Machine) : ((m >>= f : SailM β).run s) = match m.run s with
      | .ok v t => (f v).run t
      | .error e t => .error e t := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases m s <;> rfl
  intro s t x hx writes
  rw [bindRun] at hx ⊢
  cases known : m.run s with
  | error e u => rw [known] at hx; contradiction
  | ok v u =>
    rw [known] at hx
    rw [hm known writes]
    exact hf v hx writes

theorem Commutes.readOp (r : Register) : Commutes (LeanRV64D.readReg r) := by
  intro s t v hx writes
  have runRead (m : Machine) : (LeanRV64D.readReg r).run m =
      (match m.regs.get? r with
      | some value => pure value
      | _ => throw Sail.Error.Unreachable : SailM (RegisterType r)).run m := by
    unfold LeanRV64D.readReg PreSail.readReg
    have aux (k : Machine → SailM (RegisterType r)) :
        ((get >>= k : SailM (RegisterType r)).run m) = (k m).run m := rfl
    rw [aux]
    cases m.regs.get? r <;> rfl
  rw [runRead] at hx ⊢
  rw [applyPeerWrites_regs]
  cases eq : s.regs.get? r with
  | some value =>
    rw [eq] at hx
    exact Commutes.pureOp value hx writes
  | none =>
    rw [eq] at hx
    contradiction

theorem Commutes.writeOp (r : Register) (v : RegisterType r) :
    Commutes (LeanRV64D.writeReg r v) := by
  intro s t x hx writes
  change (EStateM.Result.ok () (put s r v) : EStateM.Result _ _ _) = .ok x t at hx
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj hx
  rw [← put_peers]
  rfl

theorem Commutes.readX (r : regidx) : Commutes (rX_bits r) := by
  cases r
  unfold rX_bits rX
  dsimp only
  apply Commutes.bindOp
  · split <;> first | exact Commutes.pureOp _ | exact Commutes.readOp _
  · exact fun _ => Commutes.pureOp _

theorem Commutes.writeX (r : regidx) (x : Address) : Commutes (wX_bits r x) := by
  cases r
  unfold wX_bits wX
  dsimp only
  split
  all_goals
    first
    | apply Commutes.bindOp
      · first | exact Commutes.pureOp _ | exact Commutes.writeOp _ _
      · intro v; split <;> exact Commutes.pureOp _
    | split <;> exact Commutes.pureOp _

def arithmetic : instruction → Bool
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.ADD) => true
  | _ => false

theorem Commutes.arith {i : instruction} (valid : arithmetic i = true) :
    Commutes (QEvent.RISCV64.executeScalar i) := by
  unfold arithmetic at valid
  split at valid
  · change Commutes (execute_ITYPE _ _ _ .ADDI)
    unfold execute_ITYPE
    repeat' first | exact Commutes.readX _ | exact Commutes.writeX _ _ | exact Commutes.pureOp _ | apply Commutes.bindOp | intro
  · change Commutes (execute_ITYPE _ _ _ .ANDI)
    unfold execute_ITYPE
    repeat' first | exact Commutes.readX _ | exact Commutes.writeX _ _ | exact Commutes.pureOp _ | apply Commutes.bindOp | intro
  · change Commutes (execute_RTYPE _ _ _ .ADD)
    unfold execute_RTYPE
    repeat' first | exact Commutes.readX _ | exact Commutes.writeX _ _ | exact Commutes.pureOp _ | apply Commutes.bindOp | intro
  · contradiction

end Libp2p.FanoutClearTopic.RISCV64
