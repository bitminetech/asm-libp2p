import Proofs.PeerScoreRISCV64Context
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def indexArgsEvents (c : Call) : List Observation :=
  [event c.base 22,
   event c.base 23 (some (c.frame + word 128,8)),
   event c.base 24,
   event c.base 25,
   event c.base 26]

theorem indexArgs (e : Boundary c p s) (l22 : Live c p s t 22) (fr : Frame c p s t)
    (f : File) (cur : Context c t)
    (in10 : t.regs.get? .x10 = some (c.a.peer)) :
    ∃ u, Segment c.base c.caller t f (indexArgsEvents c) u f ∧ Live c p s u 27 ∧
      Frame c p s u ∧ Context c u ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.frame) + 128) ∧
      u.regs.get? .x12 = some ((c.frame) + 136) ∧
      slotValue c p u 128 = (c.a.peer) - (c.a.state) := by
  obtain ⟨t23,r22,l23,k22,v22⟩ := l22.assign (j:=23) e f .x10 ((c.a.peer) - (c.a.state)) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_sub _ _ (.Regidx 25) (.Regidx 10) (.Regidx 10) (c.a.peer) (c.a.state)
      (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans in10)) (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans cur.state)) (IdxFind.RISCV64.put10 _ _)))
  have fr23 := fr.mem k22.mem (k22.gpr .x2 (by decide) (by decide))
  obtain ⟨t24,r23,l24,w23,k23⟩ := l23.slotStore (b:=24) (x:=(c.a.peer) - (c.a.state)) e f fr23.sp
    (.Regidx 10) 128 128 (by decide) (by decide) rfl rfl (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans v22)) rfl
  have fr24 := fr23.scratch e w23 (by decide) (k23 .x2 (by decide))
  have ex24 := Observed.RISCV64.execute_addi (prepared c.base 24 t24) _ (.Regidx 25) (.Regidx 10) 0 (c.a.state) (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ((k23 .x25 (by decide)).trans ((k22.gpr .x25 (by decide) (by decide)).trans cur.state)))) (IdxFind.RISCV64.put10 _ _)
  have z24 : (c.a.state) + sign_extend (m:=64) (0 : BitVec 12) = (c.a.state) := BitVec.add_zero _
  rw [z24] at ex24
  obtain ⟨t25,r24,l25,k24,v24⟩ := l24.assign (j:=25) e f .x10 (c.a.state) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex24)
  have fr25 := fr24.mem k24.mem (k24.gpr .x2 (by decide) (by decide))
  obtain ⟨t26,r25,l26,k25,v25⟩ := l25.assign (j:=26) e f .x11 ((c.frame) + 128) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 128 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr25.sp)) (IdxFind.RISCV64.put11 _ _)))
  have fr26 := fr25.mem k25.mem (k25.gpr .x2 (by decide) (by decide))
  obtain ⟨t27,r26,l27,k26,v26⟩ := l26.assign (j:=27) e f .x12 ((c.frame) + 136) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 12) 136 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr26.sp)) (IdxFind.RISCV64.put12 _ _)))
  have fr27 := fr26.mem k26.mem (k26.gpr .x2 (by decide) (by decide))
  have out9 : t27.regs.get? .x9 = some (c.a.peer) :=
    ((k26.gpr .x9 (by decide) (by decide)).trans ((k25.gpr .x9 (by decide) (by decide)).trans ((k24.gpr .x9 (by decide) (by decide)).trans ((k23 .x9 (by decide)).trans ((k22.gpr .x9 (by decide) (by decide)).trans cur.peer)))))
  have out21 : t27.regs.get? .x21 = some (c.a.q.now) :=
    ((k26.gpr .x21 (by decide) (by decide)).trans ((k25.gpr .x21 (by decide) (by decide)).trans ((k24.gpr .x21 (by decide) (by decide)).trans ((k23 .x21 (by decide)).trans ((k22.gpr .x21 (by decide) (by decide)).trans cur.now)))))
  have out24 : t27.regs.get? .x24 = some (c.a.output) :=
    ((k26.gpr .x24 (by decide) (by decide)).trans ((k25.gpr .x24 (by decide) (by decide)).trans ((k24.gpr .x24 (by decide) (by decide)).trans ((k23 .x24 (by decide)).trans ((k22.gpr .x24 (by decide) (by decide)).trans cur.output)))))
  have out25 : t27.regs.get? .x25 = some (c.a.state) :=
    ((k26.gpr .x25 (by decide) (by decide)).trans ((k25.gpr .x25 (by decide) (by decide)).trans ((k24.gpr .x25 (by decide) (by decide)).trans ((k23 .x25 (by decide)).trans ((k22.gpr .x25 (by decide) (by decide)).trans cur.state)))))
  have out10 : t27.regs.get? .x10 = some (c.a.state) :=
    ((k26.gpr .x10 (by decide) (by decide)).trans ((k25.gpr .x10 (by decide) (by decide)).trans v24))
  have out11 : t27.regs.get? .x11 = some ((c.frame) + 128) :=
    ((k26.gpr .x11 (by decide) (by decide)).trans v25)
  have out12 : t27.regs.get? .x12 = some ((c.frame) + 136) :=
    v26
  have slot128 : slotValue c p t27 128 = (c.a.peer) - (c.a.state) :=
    ((slotMem k26.mem c p 128).trans ((slotMem k25.mem c p 128).trans ((slotMem k24.mem c p 128).trans (w23.here e))))
  exact ⟨t27,((((r22.append r23).append r24).append r25).append r26),l27,fr27,⟨out9,out21,out24,out25⟩,out10,out11,out12,slot128⟩

end Libp2p.PeerScore.RISCV64
