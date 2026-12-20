import Proofs.PeerScoreRISCV64Compare
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem testBool (b : Bool) :
    BehaviourPenalty.RISCV64.branchTaken .BEQ (boolWord b) 0 = !b := by
  cases b <;> rfl

theorem less84 (e : Boundary c p s) (l : Live c p s t 84) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 84,event c.base 85] u f ∧
      Live c p s u (if PeerScore.Binary64.less .riscv64 (f 10) (f 11) then 86 else 91) ∧ Changed t u .x5 := by
  obtain ⟨u,run,live,kept,value⟩ := l.compare (j:=85) e f 10 11 false (.Regidx 5) .x5
    (fun x => x) rfl IdxFind.RISCV64.put5 rfl (by decide) (by decide) rfl rfl
  rw [cmpWordLt] at value
  have step := branchSegment (j:=91) (k:=86) e live f 24 (.Regidx 5) (.Regidx 0) .BEQ
    (boolWord (PeerScore.Binary64.less .riscv64 (f 10) (f 11))) 0 rfl rfl rfl
    (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans value)) rfl rfl
  rw [testBool] at step
  obtain ⟨v,br,lk,pr⟩ := step
  refine ⟨v,run.append br,?_,kept.later pr⟩
  cases h : PeerScore.Binary64.less .riscv64 (f 10) (f 11) <;> simp only [h] at lk <;> exact lk

theorem less111 (e : Boundary c p s) (l : Live c p s t 111) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 111,event c.base 112] u f ∧
      Live c p s u (if PeerScore.Binary64.less .riscv64 (f 12) (f 11) then 113 else 121) ∧ Changed t u .x5 := by
  obtain ⟨u,run,live,kept,value⟩ := l.compare (j:=112) e f 12 11 false (.Regidx 5) .x5
    (fun x => x) rfl IdxFind.RISCV64.put5 rfl (by decide) (by decide) rfl rfl
  rw [cmpWordLt] at value
  have step := branchSegment (j:=121) (k:=113) e live f 36 (.Regidx 5) (.Regidx 0) .BEQ
    (boolWord (PeerScore.Binary64.less .riscv64 (f 12) (f 11))) 0 rfl rfl rfl
    (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans value)) rfl rfl
  rw [testBool] at step
  obtain ⟨v,br,lk,pr⟩ := step
  refine ⟨v,run.append br,?_,kept.later pr⟩
  cases h : PeerScore.Binary64.less .riscv64 (f 12) (f 11) <;> simp only [h] at lk <;> exact lk

theorem less142 (e : Boundary c p s) (l : Live c p s t 142) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 142,event c.base 143] u f ∧
      Live c p s u (if PeerScore.Binary64.less .riscv64 (f 11) (f 10) then 144 else 149) ∧ Changed t u .x5 := by
  obtain ⟨u,run,live,kept,value⟩ := l.compare (j:=143) e f 11 10 false (.Regidx 5) .x5
    (fun x => x) rfl IdxFind.RISCV64.put5 rfl (by decide) (by decide) rfl rfl
  rw [cmpWordLt] at value
  have step := branchSegment (j:=149) (k:=144) e live f 24 (.Regidx 5) (.Regidx 0) .BEQ
    (boolWord (PeerScore.Binary64.less .riscv64 (f 11) (f 10))) 0 rfl rfl rfl
    (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans value)) rfl rfl
  rw [testBool] at step
  obtain ⟨v,br,lk,pr⟩ := step
  refine ⟨v,run.append br,?_,kept.later pr⟩
  cases h : PeerScore.Binary64.less .riscv64 (f 11) (f 10) <;> simp only [h] at lk <;> exact lk


end Libp2p.PeerScore.RISCV64
