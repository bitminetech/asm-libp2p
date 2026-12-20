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


def pairReadEvents (c : Call) : List Observation :=
  [event c.base 52 (some (c.frame + word 160,8)),
   event c.base 53 (some (c.frame + word 152,8)),
   event c.base 54 (some (c.frame + word 168,8)),
   event c.base 55,
   event c.base 56]

theorem pairRead (e : Boundary c p s) (l52 : Live c p s t 52) (fr : Frame c p s t)
    (f : File) {i : Nat} (cur : Cursor c t i) {tmp : Word}
    (in22 : t.regs.get? .x22 = some (c.a.params i))
    (s160 : slotValue c p t 160 = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))
    (s152 : slotValue c p t 152 = word i)
    (s168 : slotValue c p t 168 = tmp) :
    ∃ u, Segment c.base c.caller t f (pairReadEvents c) u f ∧ Live c p s u 57 ∧
      Frame c p s u ∧ Cursor c u i ∧
      u.regs.get? .x22 = some (c.a.params i) ∧
      u.regs.get? .x23 = some ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) := by
  obtain ⟨t53,r52,l53,k52,v52⟩ := l52.slotLoad (b:=53) e f fr.sp (.Regidx 10) .x10 (fun x => x)
    160 160 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put10 rfl (by decide) (by decide) rfl
  have value52 := v52.trans (congrArg some s160)
  have fr53 := fr.mem k52.mem (k52.gpr .x2 (by decide) (by decide))
  obtain ⟨t54,r53,l54,k53,v53⟩ := l53.slotLoad (b:=54) e f fr53.sp (.Regidx 11) .x11 (fun x => x)
    152 152 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put11 rfl (by decide) (by decide) rfl
  have value53 := v53.trans (congrArg some ((slotMem k52.mem c p 152).trans s152))
  have fr54 := fr53.mem k53.mem (k53.gpr .x2 (by decide) (by decide))
  obtain ⟨t55,r54,l55,k54,v54⟩ := l54.slotLoad (b:=55) e f fr54.sp (.Regidx 14) .x14 (fun x => x)
    168 168 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put14 rfl (by decide) (by decide) rfl
  have value54 := v54.trans (congrArg some ((slotMem k53.mem c p 168).trans ((slotMem k52.mem c p 168).trans s168)))
  have fr55 := fr54.mem k54.mem (k54.gpr .x2 (by decide) (by decide))
  obtain ⟨t56,r55,l56,k55,v55⟩ := l55.assign (j:=56) e f .x10 ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_add _ _ (.Regidx 10) (.Regidx 25) (.Regidx 10) (c.a.state) (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))
      (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ((k54.gpr .x25 (by decide) (by decide)).trans ((k53.gpr .x25 (by decide) (by decide)).trans ((k52.gpr .x25 (by decide) (by decide)).trans cur.state))))) (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans ((k54.gpr .x10 (by decide) (by decide)).trans ((k53.gpr .x10 (by decide) (by decide)).trans value52)))) (IdxFind.RISCV64.put10 _ _)))
  have fr56 := fr55.mem k55.mem (k55.gpr .x2 (by decide) (by decide))
  have ex56 := Observed.RISCV64.execute_addi (prepared c.base 56 t56) _ (.Regidx 10) (.Regidx 23) 0 ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans v55)) (YamuxEmit.RISCV64.put23 _ _)
  have z56 : ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) + sign_extend (m:=64) (0 : BitVec 12) = ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) := BitVec.add_zero _
  rw [z56] at ex56
  obtain ⟨t57,r56,l57,k56,v56⟩ := l56.assign (j:=57) e f .x23 ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex56)
  have fr57 := fr56.mem k56.mem (k56.gpr .x2 (by decide) (by decide))
  have out9 : t57.regs.get? .x9 = some (c.a.peer) :=
    ((k56.gpr .x9 (by decide) (by decide)).trans ((k55.gpr .x9 (by decide) (by decide)).trans ((k54.gpr .x9 (by decide) (by decide)).trans ((k53.gpr .x9 (by decide) (by decide)).trans ((k52.gpr .x9 (by decide) (by decide)).trans cur.peer)))))
  have out21 : t57.regs.get? .x21 = some (c.a.q.now) :=
    ((k56.gpr .x21 (by decide) (by decide)).trans ((k55.gpr .x21 (by decide) (by decide)).trans ((k54.gpr .x21 (by decide) (by decide)).trans ((k53.gpr .x21 (by decide) (by decide)).trans ((k52.gpr .x21 (by decide) (by decide)).trans cur.now)))))
  have out24 : t57.regs.get? .x24 = some (c.a.output) :=
    ((k56.gpr .x24 (by decide) (by decide)).trans ((k55.gpr .x24 (by decide) (by decide)).trans ((k54.gpr .x24 (by decide) (by decide)).trans ((k53.gpr .x24 (by decide) (by decide)).trans ((k52.gpr .x24 (by decide) (by decide)).trans cur.output)))))
  have out25 : t57.regs.get? .x25 = some (c.a.state) :=
    ((k56.gpr .x25 (by decide) (by decide)).trans ((k55.gpr .x25 (by decide) (by decide)).trans ((k54.gpr .x25 (by decide) (by decide)).trans ((k53.gpr .x25 (by decide) (by decide)).trans ((k52.gpr .x25 (by decide) (by decide)).trans cur.state)))))
  have out18 : t57.regs.get? .x18 = some (word c.a.index) :=
    ((k56.gpr .x18 (by decide) (by decide)).trans ((k55.gpr .x18 (by decide) (by decide)).trans ((k54.gpr .x18 (by decide) (by decide)).trans ((k53.gpr .x18 (by decide) (by decide)).trans ((k52.gpr .x18 (by decide) (by decide)).trans cur.index)))))
  have out19 : t57.regs.get? .x19 = some (word i) :=
    ((k56.gpr .x19 (by decide) (by decide)).trans ((k55.gpr .x19 (by decide) (by decide)).trans ((k54.gpr .x19 (by decide) (by decide)).trans ((k53.gpr .x19 (by decide) (by decide)).trans ((k52.gpr .x19 (by decide) (by decide)).trans cur.topic)))))
  have out20 : t57.regs.get? .x20 = some (word c.a.q.topicCount) :=
    ((k56.gpr .x20 (by decide) (by decide)).trans ((k55.gpr .x20 (by decide) (by decide)).trans ((k54.gpr .x20 (by decide) (by decide)).trans ((k53.gpr .x20 (by decide) (by decide)).trans ((k52.gpr .x20 (by decide) (by decide)).trans cur.limit)))))
  have out22 : t57.regs.get? .x22 = some (c.a.params i) :=
    ((k56.gpr .x22 (by decide) (by decide)).trans ((k55.gpr .x22 (by decide) (by decide)).trans ((k54.gpr .x22 (by decide) (by decide)).trans ((k53.gpr .x22 (by decide) (by decide)).trans ((k52.gpr .x22 (by decide) (by decide)).trans in22)))))
  have out23 : t57.regs.get? .x23 = some ((c.a.state) + (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))) :=
    v56
  exact ⟨t57,((((r52.append r53).append r54).append r55).append r56),l57,fr57,⟨⟨out9,out21,out24,out25⟩,out18,out19,out20⟩,out22,out23⟩

end Libp2p.PeerScore.RISCV64
