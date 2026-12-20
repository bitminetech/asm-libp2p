import Proofs.PeerScoreRISCV64FloatingMemory
import Proofs.PeerScoreRISCV64Minimum
import Proofs.PeerScoreRISCV64Branch
import Proofs.YamuxEmitRISCV64Link

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u v : Machine} {i j : Fin 166} {f g h : File}

theorem Segment.append {b stop : Word} {xs ys : List Observation}
    (l : Segment b stop t f xs u g) (r : Segment b stop u g ys v h) :
    Segment b stop t f (xs ++ ys) v h := by
  induction l with
  | done => exact r
  | next site pre mem pc fetched decoded retired _ ih =>
    exact .next site pre mem pc fetched decoded retired (ih r)

def integer (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .mstatus ∧ r ≠ .fcsr ∧
    r ∉ [Register.f0,.f1,.f10,.f11,.f12,.f17]

instance (r : Register) : Decidable (integer r) := by unfold integer; infer_instance

structure Preserves (t u : Machine) : Prop where
  mem : u.mem = t.mem
  gpr : ∀ r, integer r → u.regs.get? r = t.regs.get? r

theorem Preserves.trans (a : Preserves t u) (b : Preserves u v) : Preserves t v :=
  ⟨b.mem.trans a.mem,fun r hr => (b.gpr r hr).trans (a.gpr r hr)⟩

theorem Preserves.load (a : Preserves t u) (p : Mapping) (x : Word) :
    loadWord p u x = loadWord p t x := by
  unfold loadWord Placement.view
  rw [a.mem]

theorem preservesResult (b : Word) (i : Fin 166) (t : Machine) (d : Destination)
    (ctl : BitVec 32) (status : Word) (ans : BitVec 5 × Word) :
    Preserves t (withResult b i t d ctl status ans) := by
  refine ⟨resultMem _ _ _ _ _,?_⟩
  rintro r ⟨pc,next,m,fc,fp⟩
  rw [withResult,getOther _ _ _ _ pc,resultOther _ _ _ _ _ fp m fc,prepare_read next]

theorem preservesValue (b : Word) (i : Fin 166) (t : Machine) (d : Destination)
    (status x : Word) : Preserves t (withValue b i t d status x) := by
  refine ⟨by cases d <;> rfl,?_⟩
  rintro r ⟨pc,next,m,fc,fp⟩
  rw [withValue,getOther _ _ _ _ pc,dirtyOther _ _ m,putLowOther _ _ _ fp,prepare_read next]

def Step (c : Call) (p : Mapping) (s t : Machine) (f : File) (i j : Fin 166)
    (addr : Option (Word × Nat)) (g : File) : Prop :=
  ∃ u, Segment c.base c.caller t f [event c.base i addr] u g ∧ Live c p s u j ∧ Preserves t u

theorem stepOf (h : EdgeD c i t u f g) (l : Live c p s u j) (pr : Preserves t u)
    {addr : Option (Word × Nat)} (ev : observe c.base (siteAt i) t = event c.base i addr) :
    Step c p s t f i j addr g := by
  refine ⟨u,?_,l,pr⟩
  rw [← ev]
  exact h (.done _ _)

theorem Live.binary (l : Live c p s t i) (e : Boundary c p s) (f : File)
    (d : Destination) (a b : BitVec 5) (op : Word → Word → BitVec 5 × Word)
    (shape : executeScalar (siteAt i).scalar f =
      Binary64.binary f (.Fregidx b) (.Fregidx a) .RM_DYN (.Fregidx d.idx) op)
    (ev : observe c.base (siteAt i) t = event c.base i none)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    Step c p s t f i j none (Binary64.write f (.Fregidx d.idx) (op (f a) (f b)).2) := by
  obtain ⟨ctl,status,sc,mode,ms⟩ := resultCSR e l.stable
  have run := binary_run f d (prepared c.base i t) ctl status
    ((prepare_read (by decide)).trans sc) mode ((prepare_read (by decide)).trans ms) a b op
  rw [← shape] at run
  obtain ⟨edge,live⟩ := l.arithmetic e d (op (f a) (f b)) sc ms run seq
  exact stepOf edge live (preservesResult _ _ _ _ _ _ _) ev

theorem Live.fld (l : Live c p s t i) (e : Boundary c p s) (f : File)
    {ptr a x : Word} (src : regidx) (imm : BitVec 12) (d : Destination)
    (shape : (siteAt i).scalar = .LOAD_FP (imm,src,.Fregidx d.idx,8))
    (ok : c.access a 8) (align : a.toNat % 8 = 0)
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (value : loadWord p t a = x)
    (ev : observe c.base (siteAt i) t = event c.base i (some (a,8)))
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    Step c p s t f i j (some (a,8)) (Binary64.write f (.Fregidx d.idx) x) := by
  obtain ⟨ctl,status,sc,mode,ms⟩ := resultCSR e l.stable
  obtain ⟨edge,live⟩ := l.loadD f e src imm d shape ok align effective pointer value ms seq
  exact stepOf edge live (preservesValue _ _ _ _ _ _) ev

end Libp2p.PeerScore.RISCV64
