import Proofs.PeerScoreRISCV64Condition
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


variable {i j : Fin 166}

theorem Live.assign (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (reg : Register) (x : RegisterType reg)
    (vol : volatile reg = true) (next : .nextPC ≠ reg) (pc : reg ≠ .PC)
    (seq : sequentialTarget 0 i = sitePC 0 j)
    (obs : observe c.base (siteAt i) t = event c.base i)
    (effect : ∀ g, (executeScalar (siteAt i).scalar g).run (prepared c.base i t) =
      .ok (.Retire_Success (),g) (put (prepared c.base i t) reg x)) :
    ∃ u, Segment c.base c.caller t f [event c.base i] u f ∧ Live c p s u j ∧
      Changed t u reg ∧ u.regs.get? reg = some x := by
  obtain ⟨edge,live⟩ := l.writeReg e reg x vol next seq effect
  refine ⟨_,?_,live,⟨rfl,fun r hr ne => advance_other _ _ _ _ _ _ hr.1 hr.2.1 ne⟩,
    advance_known _ _ _ _ _ pc⟩
  rw [← obs]
  exact edge f (.done _ _)

theorem Live.move (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (d : Destination) (src : regidx) (x : Word)
    (shape : (siteAt i).scalar = .F_UN_F_TYPE_D (src,.Fregidx d.idx,.FMV_D_X))
    (read : (rX_bits src).run (prepared c.base i t) = .ok x (prepared c.base i t))
    (obs : observe c.base (siteAt i) t = event c.base i)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    Step c p s t f i j none (setD f d.idx x) := by
  obtain ⟨_,status,_,_,ms⟩ := resultCSR e l.stable
  have ex := move_run f d (prepared c.base i t) status x ((prepare_read (by decide)).trans ms) src read
  obtain ⟨edge,live⟩ := l.value (f:=f) e d x ms (by rw [shape];exact ex) seq
  exact stepOf edge live (preservesValue _ _ _ _ _ _) obs

theorem Live.minimum (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (d : Destination) (a b : BitVec 5)
    (shape : (siteAt i).scalar = .F_BIN_F_TYPE_D (.Fregidx b,.Fregidx a,.Fregidx d.idx,.FMIN_D))
    (obs : observe c.base (siteAt i) t = event c.base i)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    Step c p s t f i j none (setD f d.idx (Binary64.minValue (f a) (f b))) := by
  obtain ⟨ctl,status,sc,_,ms⟩ := resultCSR e l.stable
  have ex := min_run f d (prepared c.base i t) ctl status ((prepare_read (by decide)).trans sc)
    ((prepare_read (by decide)).trans ms) a b
  obtain ⟨edge,live⟩ := l.arithmetic (f:=f) e d ((fle_D (f a) (f b) true).2, Binary64.minValue (f a) (f b))
    sc ms (by rw [shape];exact ex) seq
  exact stepOf edge live (preservesResult _ _ _ _ _ _ _) obs

def asFloat (x : Word) := Binary64.rounded (BehaviourPenalty.roundedCount x)

theorem Live.convert (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (d : Destination) (src : regidx) (x : Word)
    (shape : (siteAt i).scalar = .F_UN_RM_XF_TYPE_D (src,.RM_DYN,.Fregidx d.idx,.FCVT_D_LU))
    (read : (rX_bits src).run (prepared c.base i t) = .ok x (prepared c.base i t))
    (obs : observe c.base (siteAt i) t = event c.base i)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    Step c p s t f i j none (setD f d.idx (asFloat x).2) := by
  obtain ⟨ctl,status,sc,mode,ms⟩ := resultCSR e l.stable
  have ex := convert_run asFloat f d (prepared c.base i t) ctl status
    ((prepare_read (by decide)).trans sc) mode ((prepare_read (by decide)).trans ms) src x read
  obtain ⟨edge,live⟩ := l.arithmetic (f:=f) e d (asFloat x) sc ms (by rw [shape];exact ex) seq
  exact stepOf edge live (preservesResult _ _ _ _ _ _ _) obs

theorem boolAnd (x y : Bool) : boolWord x &&& boolWord y = boolWord (x && y) := by
  cases x <;> cases y <;> rfl

theorem boolNE (x : Bool) : BehaviourPenalty.RISCV64.branchTaken .BNE (boolWord x) 0 = x := by
  cases x <;> rfl

theorem shift39 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (39 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 39 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (39 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
      (value <<< (39 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

end Libp2p.PeerScore.RISCV64
