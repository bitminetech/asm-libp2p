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


def paramArgsEvents (c : Call) : List Observation :=
  [event c.base 33,
   event c.base 34 (some (c.frame + word 144,8)),
   event c.base 35,
   event c.base 36,
   event c.base 37]

theorem paramArgs (e : Boundary c p s) (l33 : Live c p s t 33) (fr : Frame c p s t)
    (f : File) {i : Nat} (cur : Cursor c t i) :
    ∃ u, Segment c.base c.caller t f (paramArgsEvents c) u f ∧ Live c p s u 38 ∧
      Frame c p s u ∧ Cursor c u i ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.frame) + 144) ∧
      u.regs.get? .x12 = some ((c.frame) + 152) ∧
      slotValue c p u 144 = word i := by
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 t) _ (.Regidx 19) (.Regidx 10) 0 (word i) (YamuxEmit.RISCV64.reg19 _ _ ((prepare_read (by decide)).trans cur.topic)) (IdxFind.RISCV64.put10 _ _)
  have z33 : (word i) + sign_extend (m:=64) (0 : BitVec 12) = (word i) := BitVec.add_zero _
  rw [z33] at ex33
  obtain ⟨t34,r33,l34,k33,v33⟩ := l33.assign (j:=34) e f .x10 (word i) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex33)
  have fr34 := fr.mem k33.mem (k33.gpr .x2 (by decide) (by decide))
  obtain ⟨t35,r34,l35,w34,k34⟩ := l34.slotStore (b:=35) (x:=word i) e f fr34.sp
    (.Regidx 10) 144 144 (by decide) (by decide) rfl rfl (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans v33)) rfl
  have fr35 := fr34.scratch e w34 (by decide) (k34 .x2 (by decide))
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 t35) _ (.Regidx 25) (.Regidx 10) 0 (c.a.state) (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ((k34 .x25 (by decide)).trans ((k33.gpr .x25 (by decide) (by decide)).trans cur.state)))) (IdxFind.RISCV64.put10 _ _)
  have z35 : (c.a.state) + sign_extend (m:=64) (0 : BitVec 12) = (c.a.state) := BitVec.add_zero _
  rw [z35] at ex35
  obtain ⟨t36,r35,l36,k35,v35⟩ := l35.assign (j:=36) e f .x10 (c.a.state) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex35)
  have fr36 := fr35.mem k35.mem (k35.gpr .x2 (by decide) (by decide))
  obtain ⟨t37,r36,l37,k36,v36⟩ := l36.assign (j:=37) e f .x11 ((c.frame) + 144) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 144 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr36.sp)) (IdxFind.RISCV64.put11 _ _)))
  have fr37 := fr36.mem k36.mem (k36.gpr .x2 (by decide) (by decide))
  obtain ⟨t38,r37,l38,k37,v37⟩ := l37.assign (j:=38) e f .x12 ((c.frame) + 152) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 12) 152 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr37.sp)) (IdxFind.RISCV64.put12 _ _)))
  have fr38 := fr37.mem k37.mem (k37.gpr .x2 (by decide) (by decide))
  have out9 : t38.regs.get? .x9 = some (c.a.peer) :=
    ((k37.gpr .x9 (by decide) (by decide)).trans ((k36.gpr .x9 (by decide) (by decide)).trans ((k35.gpr .x9 (by decide) (by decide)).trans ((k34 .x9 (by decide)).trans ((k33.gpr .x9 (by decide) (by decide)).trans cur.peer)))))
  have out21 : t38.regs.get? .x21 = some (c.a.q.now) :=
    ((k37.gpr .x21 (by decide) (by decide)).trans ((k36.gpr .x21 (by decide) (by decide)).trans ((k35.gpr .x21 (by decide) (by decide)).trans ((k34 .x21 (by decide)).trans ((k33.gpr .x21 (by decide) (by decide)).trans cur.now)))))
  have out24 : t38.regs.get? .x24 = some (c.a.output) :=
    ((k37.gpr .x24 (by decide) (by decide)).trans ((k36.gpr .x24 (by decide) (by decide)).trans ((k35.gpr .x24 (by decide) (by decide)).trans ((k34 .x24 (by decide)).trans ((k33.gpr .x24 (by decide) (by decide)).trans cur.output)))))
  have out25 : t38.regs.get? .x25 = some (c.a.state) :=
    ((k37.gpr .x25 (by decide) (by decide)).trans ((k36.gpr .x25 (by decide) (by decide)).trans ((k35.gpr .x25 (by decide) (by decide)).trans ((k34 .x25 (by decide)).trans ((k33.gpr .x25 (by decide) (by decide)).trans cur.state)))))
  have out18 : t38.regs.get? .x18 = some (word c.a.index) :=
    ((k37.gpr .x18 (by decide) (by decide)).trans ((k36.gpr .x18 (by decide) (by decide)).trans ((k35.gpr .x18 (by decide) (by decide)).trans ((k34 .x18 (by decide)).trans ((k33.gpr .x18 (by decide) (by decide)).trans cur.index)))))
  have out19 : t38.regs.get? .x19 = some (word i) :=
    ((k37.gpr .x19 (by decide) (by decide)).trans ((k36.gpr .x19 (by decide) (by decide)).trans ((k35.gpr .x19 (by decide) (by decide)).trans ((k34 .x19 (by decide)).trans ((k33.gpr .x19 (by decide) (by decide)).trans cur.topic)))))
  have out20 : t38.regs.get? .x20 = some (word c.a.q.topicCount) :=
    ((k37.gpr .x20 (by decide) (by decide)).trans ((k36.gpr .x20 (by decide) (by decide)).trans ((k35.gpr .x20 (by decide) (by decide)).trans ((k34 .x20 (by decide)).trans ((k33.gpr .x20 (by decide) (by decide)).trans cur.limit)))))
  have out10 : t38.regs.get? .x10 = some (c.a.state) :=
    ((k37.gpr .x10 (by decide) (by decide)).trans ((k36.gpr .x10 (by decide) (by decide)).trans v35))
  have out11 : t38.regs.get? .x11 = some ((c.frame) + 144) :=
    ((k37.gpr .x11 (by decide) (by decide)).trans v36)
  have out12 : t38.regs.get? .x12 = some ((c.frame) + 152) :=
    v37
  have slot144 : slotValue c p t38 144 = word i :=
    ((slotMem k37.mem c p 144).trans ((slotMem k36.mem c p 144).trans ((slotMem k35.mem c p 144).trans (w34.here e))))
  exact ⟨t38,((((r33.append r34).append r35).append r36).append r37),l38,fr38,⟨⟨out9,out21,out24,out25⟩,out18,out19,out20⟩,out10,out11,out12,slot144⟩

end Libp2p.PeerScore.RISCV64
