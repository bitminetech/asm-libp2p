import Proofs.ConnOutARM64Restore
import Proofs.ConnOutARM64Loop

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

theorem copy (e : CallBoundary b s q) (f : fits q)
    (i n : Nat) (len : i+n = q.message.total) (a : Cursor b s t q i) :
    ∃ u, Segment b t (copying b (frame s+40) (dest (s.readReg64 .x0) q) i n) u ∧
      Fixed s u ∧ u.pc = b+96 ∧ u.readReg64 .x0 = status q ∧
      u.mem = emit Memory.write8 (dest (s.readReg64 .x0) q) q i t.mem n := by
  induction n generalizing t i with
  | succ n ih =>
    obtain ⟨u,head,c,mem⟩ := stepCopy e f (by omega) a
    obtain ⟨v,tail,d,pc,x,m⟩ := ih (i+1) (by omega) c
    exact ⟨v,head.append tail,d,pc,x,by rw [m,mem,emit]⟩
  | zero =>
    have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
    let path : List (Fin 26) := [18,19]
    have z : (AddWithCarry64 (r64 t .x2) (~~~(r64 t .x3)) true).2.z = true := by
      unfold r64; rw [compare_z,beq_iff_eq,a.idx,a.count,show i = q.message.total by omega]
    have loc : Located b t path := by
      simp [Located,allowed,path,scalar,address,State.setPState,State.setPC,a.live,a.pc,im]
    have recd : trace b t path = copying b (frame s+40) (dest (s.readReg64 .x0) q) i 0 := by
      simp [path,trace,copying,scalar,address,accesses,MsPut.ARM64.accesses,instructions,
        State.setPC,State.setPState,a.pc]
    refine ⟨roll b t path,recd ▸ loc.run,?_⟩
    have eq : roll b t path =
        (t.setPState (AddWithCarry64 (r64 t .x2) (~~~(r64 t .x3)) true).2).setPC (b+96) := by
      simp [roll,path,scalar,address,State.setPC,State.setPState,r64] at z ⊢
      exact z
    rw [eq]
    exact ⟨⟨a.live,a.stack,a.other,a.regs⟩,rfl,a.result,rfl⟩

def lead (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+40,[])] ++ (if fits q then prepare b s ++
    copying b (frame s+40) (dest (s.readReg64 .x0) q) 0 q.message.total else [])

theorem commit (e : CallBoundary b s q) (a : Resume b s t q) :
    ∃ u, Segment b t (lead b s q) u ∧ Done b s u q := by
  unfold lead
  by_cases f : fits q
  · rw [if_pos f,← List.append_assoc]
    obtain ⟨u,head,c,mem⟩ := setup e a f
    obtain ⟨v,body,d,pc,x,m⟩ := copy e f 0 _ (Nat.zero_add _) c
    refine ⟨v,head.append body,⟨d,pc,?_,x⟩⟩
    rw [m,mem,expected,reference,reserved e.valid f,(size e.valid).1]
    rfl
  rw [if_neg f,List.append_nil]
  exact skip e a f

end Libp2p.ConnOut.ARM64
