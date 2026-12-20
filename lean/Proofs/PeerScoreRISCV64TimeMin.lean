import Proofs.PeerScoreRISCV64TimeNan
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def min69Events (c : Call) (x y : Word) :=
  [event c.base 69,event c.base 70,event c.base 71,event c.base 72,event c.base 73] ++
  if Binary64.eqValue x x && Binary64.eqValue y y then []
  else [event c.base 74,event c.base 75,event c.base 76]

theorem min69 (e : Boundary c p s) (l : Live c p s t 69) (f : File) :
    ∃ u g, Segment c.base c.caller t f (min69Events c (f 10) (f 11)) u g ∧
      Live c p s u 77 ∧ Scratch t u ∧
      g 0 = f 0 ∧ g 1 = f 1 ∧ g 10 = PeerScore.Binary64.minimum .riscv64 (f 10) (f 11) := by
  obtain ⟨a,r1,l1,k1,x⟩ := l.compare (j:=70) e f 10 10 true (.Regidx 30) .x30
    (fun v => v) rfl IdxFind.RISCV64.put30 rfl (by decide) (by decide) rfl rfl
  obtain ⟨b,r2,l2,k2,y⟩ := l1.compare (j:=71) e f 11 11 true (.Regidx 31) .x31
    (fun v => v) rfl IdxFind.RISCV64.put31 rfl (by decide) (by decide) rfl rfl
  rw [cmpWordEq] at x y
  obtain ⟨z,r3,l3,k3,both⟩ := maskAnd (j:=72) e l2 f
    ((k2.gpr .x30 (by decide) (by decide)).trans x) y rfl rfl rfl
  let g := setD f 10 (Binary64.minValue (f 10) (f 11))
  obtain ⟨w,r4,l4,k4⟩ := l3.minimum (j:=73) e f .left 10 11 rfl rfl rfl
  have test := branchSegment (j:=77) (k:=74) e l4 g 16 (.Regidx 30) (.Regidx 0) .BNE
    (boolWord (Binary64.eqValue (f 10) (f 10) && Binary64.eqValue (f 11) (f 11))) 0 rfl rfl rfl
    (IdxFind.RISCV64.reg30 _ _ ((prepare_read (by decide)).trans ((k4.gpr .x30 (by decide)).trans both))) rfl rfl
  rw [boolNE] at test
  obtain ⟨v,r5,l5,k5⟩ := test
  have keep := ((((k1.scratch (by decide)).trans (k2.scratch (by decide))).trans
    (k3.scratch (by decide))).trans k4.scratch).trans k5.scratch
  have path := (((r1.append r2).append r3).append r4).append r5
  have result := guardedMin (f 10) (f 11)
  cases ok : Binary64.eqValue (f 10) (f 10) && Binary64.eqValue (f 11) (f 11)
  · simp only [ok,Bool.false_eq_true,if_false] at l5 result
    obtain ⟨u,r6,live,k6⟩ := canonical74 e l5 g
    refine ⟨u,setD g 10 0x7ff8000000000000,?_,live,keep.trans k6,rfl,rfl,?_⟩
    · simp only [min69Events,ok,Bool.false_eq_true,if_false]
      exact path.append r6
    · exact result
  · simp only [ok,if_true] at l5 result
    refine ⟨v,g,?_,l5,keep,rfl,rfl,result⟩
    simp only [min69Events,ok,if_true,List.append_nil]
    exact path

end Libp2p.PeerScore.RISCV64
