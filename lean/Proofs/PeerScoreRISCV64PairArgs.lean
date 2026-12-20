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


def pairArgsEvents (c : Call) : List Observation :=
  [event c.base 41,
   event c.base 42,
   event c.base 43,
   event c.base 44,
   event c.base 45 (some (c.frame + word 144,8)),
   event c.base 46 (some (c.frame + word 152,8)),
   event c.base 47 (some (c.frame + word 168,8)),
   event c.base 48,
   event c.base 49,
   event c.base 50]

theorem pairArgs (e : Boundary c p s) (l41 : Live c p s t 41) (fr : Frame c p s t)
    (f : File) {i : Nat} (cur : Cursor c t i) {tmp : Word}
    (in10 : t.regs.get? .x10 = some (word (Params.paramsOffset c.a.table i)))
    (in14 : t.regs.get? .x14 = some (tmp)) :
    ∃ u, Segment c.base c.caller t f (pairArgsEvents c) u f ∧ Live c p s u 51 ∧
      Frame c p s u ∧ Cursor c u i ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.frame) + 144) ∧
      u.regs.get? .x12 = some ((c.frame) + 160) ∧
      u.regs.get? .x22 = some ((c.a.state) + (word (Params.paramsOffset c.a.table i))) ∧
      slotValue c p u 144 = word c.a.index ∧
      slotValue c p u 152 = word i ∧
      slotValue c p u 168 = tmp := by
  obtain ⟨t42,r41,l42,k41,v41⟩ := l41.assign (j:=42) e f .x10 ((c.a.state) + (word (Params.paramsOffset c.a.table i))) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_add _ _ (.Regidx 10) (.Regidx 25) (.Regidx 10) (c.a.state) (word (Params.paramsOffset c.a.table i))
      (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans cur.state)) (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans in10)) (IdxFind.RISCV64.put10 _ _)))
  have fr42 := fr.mem k41.mem (k41.gpr .x2 (by decide) (by decide))
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 t42) _ (.Regidx 10) (.Regidx 22) 0 ((c.a.state) + (word (Params.paramsOffset c.a.table i))) (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans v41)) (YamuxEmit.RISCV64.put22 _ _)
  have z42 : ((c.a.state) + (word (Params.paramsOffset c.a.table i))) + sign_extend (m:=64) (0 : BitVec 12) = ((c.a.state) + (word (Params.paramsOffset c.a.table i))) := BitVec.add_zero _
  rw [z42] at ex42
  obtain ⟨t43,r42,l43,k42,v42⟩ := l42.assign (j:=43) e f .x22 ((c.a.state) + (word (Params.paramsOffset c.a.table i))) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex42)
  have fr43 := fr42.mem k42.mem (k42.gpr .x2 (by decide) (by decide))
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 t43) _ (.Regidx 18) (.Regidx 10) 0 (word c.a.index) (YamuxEmit.RISCV64.reg18 _ _ ((prepare_read (by decide)).trans ((k42.gpr .x18 (by decide) (by decide)).trans ((k41.gpr .x18 (by decide) (by decide)).trans cur.index)))) (IdxFind.RISCV64.put10 _ _)
  have z43 : (word c.a.index) + sign_extend (m:=64) (0 : BitVec 12) = (word c.a.index) := BitVec.add_zero _
  rw [z43] at ex43
  obtain ⟨t44,r43,l44,k43,v43⟩ := l43.assign (j:=44) e f .x10 (word c.a.index) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex43)
  have fr44 := fr43.mem k43.mem (k43.gpr .x2 (by decide) (by decide))
  have ex44 := Observed.RISCV64.execute_addi (prepared c.base 44 t44) _ (.Regidx 19) (.Regidx 11) 0 (word i) (YamuxEmit.RISCV64.reg19 _ _ ((prepare_read (by decide)).trans ((k43.gpr .x19 (by decide) (by decide)).trans ((k42.gpr .x19 (by decide) (by decide)).trans ((k41.gpr .x19 (by decide) (by decide)).trans cur.topic))))) (IdxFind.RISCV64.put11 _ _)
  have z44 : (word i) + sign_extend (m:=64) (0 : BitVec 12) = (word i) := BitVec.add_zero _
  rw [z44] at ex44
  obtain ⟨t45,r44,l45,k44,v44⟩ := l44.assign (j:=45) e f .x11 (word i) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex44)
  have fr45 := fr44.mem k44.mem (k44.gpr .x2 (by decide) (by decide))
  obtain ⟨t46,r45,l46,w45,k45⟩ := l45.slotStore (b:=46) (x:=word c.a.index) e f fr45.sp
    (.Regidx 10) 144 144 (by decide) (by decide) rfl rfl (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans ((k44.gpr .x10 (by decide) (by decide)).trans v43))) rfl
  have fr46 := fr45.scratch e w45 (by decide) (k45 .x2 (by decide))
  obtain ⟨t47,r46,l47,w46,k46⟩ := l46.slotStore (b:=47) (x:=word i) e f fr46.sp
    (.Regidx 11) 152 152 (by decide) (by decide) rfl rfl (IdxFind.RISCV64.reg11 _ _ ((prepare_read (by decide)).trans ((k45 .x11 (by decide)).trans v44))) rfl
  have fr47 := fr46.scratch e w46 (by decide) (k46 .x2 (by decide))
  obtain ⟨t48,r47,l48,w47,k47⟩ := l47.slotStore (b:=48) (x:=tmp) e f fr47.sp
    (.Regidx 14) 168 168 (by decide) (by decide) rfl rfl (IdxFind.RISCV64.reg14 _ _ ((prepare_read (by decide)).trans ((k46 .x14 (by decide)).trans ((k45 .x14 (by decide)).trans ((k44.gpr .x14 (by decide) (by decide)).trans ((k43.gpr .x14 (by decide) (by decide)).trans ((k42.gpr .x14 (by decide) (by decide)).trans ((k41.gpr .x14 (by decide) (by decide)).trans in14)))))))) rfl
  have fr48 := fr47.scratch e w47 (by decide) (k47 .x2 (by decide))
  have ex48 := Observed.RISCV64.execute_addi (prepared c.base 48 t48) _ (.Regidx 25) (.Regidx 10) 0 (c.a.state) (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ((k47 .x25 (by decide)).trans ((k46 .x25 (by decide)).trans ((k45 .x25 (by decide)).trans ((k44.gpr .x25 (by decide) (by decide)).trans ((k43.gpr .x25 (by decide) (by decide)).trans ((k42.gpr .x25 (by decide) (by decide)).trans ((k41.gpr .x25 (by decide) (by decide)).trans cur.state))))))))) (IdxFind.RISCV64.put10 _ _)
  have z48 : (c.a.state) + sign_extend (m:=64) (0 : BitVec 12) = (c.a.state) := BitVec.add_zero _
  rw [z48] at ex48
  obtain ⟨t49,r48,l49,k48,v48⟩ := l48.assign (j:=49) e f .x10 (c.a.state) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex48)
  have fr49 := fr48.mem k48.mem (k48.gpr .x2 (by decide) (by decide))
  obtain ⟨t50,r49,l50,k49,v49⟩ := l49.assign (j:=50) e f .x11 ((c.frame) + 144) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 144 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr49.sp)) (IdxFind.RISCV64.put11 _ _)))
  have fr50 := fr49.mem k49.mem (k49.gpr .x2 (by decide) (by decide))
  obtain ⟨t51,r50,l51,k50,v50⟩ := l50.assign (j:=51) e f .x12 ((c.frame) + 160) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 12) 160 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr50.sp)) (IdxFind.RISCV64.put12 _ _)))
  have fr51 := fr50.mem k50.mem (k50.gpr .x2 (by decide) (by decide))
  have out9 : t51.regs.get? .x9 = some (c.a.peer) :=
    ((k50.gpr .x9 (by decide) (by decide)).trans ((k49.gpr .x9 (by decide) (by decide)).trans ((k48.gpr .x9 (by decide) (by decide)).trans ((k47 .x9 (by decide)).trans ((k46 .x9 (by decide)).trans ((k45 .x9 (by decide)).trans ((k44.gpr .x9 (by decide) (by decide)).trans ((k43.gpr .x9 (by decide) (by decide)).trans ((k42.gpr .x9 (by decide) (by decide)).trans ((k41.gpr .x9 (by decide) (by decide)).trans cur.peer))))))))))
  have out21 : t51.regs.get? .x21 = some (c.a.q.now) :=
    ((k50.gpr .x21 (by decide) (by decide)).trans ((k49.gpr .x21 (by decide) (by decide)).trans ((k48.gpr .x21 (by decide) (by decide)).trans ((k47 .x21 (by decide)).trans ((k46 .x21 (by decide)).trans ((k45 .x21 (by decide)).trans ((k44.gpr .x21 (by decide) (by decide)).trans ((k43.gpr .x21 (by decide) (by decide)).trans ((k42.gpr .x21 (by decide) (by decide)).trans ((k41.gpr .x21 (by decide) (by decide)).trans cur.now))))))))))
  have out24 : t51.regs.get? .x24 = some (c.a.output) :=
    ((k50.gpr .x24 (by decide) (by decide)).trans ((k49.gpr .x24 (by decide) (by decide)).trans ((k48.gpr .x24 (by decide) (by decide)).trans ((k47 .x24 (by decide)).trans ((k46 .x24 (by decide)).trans ((k45 .x24 (by decide)).trans ((k44.gpr .x24 (by decide) (by decide)).trans ((k43.gpr .x24 (by decide) (by decide)).trans ((k42.gpr .x24 (by decide) (by decide)).trans ((k41.gpr .x24 (by decide) (by decide)).trans cur.output))))))))))
  have out25 : t51.regs.get? .x25 = some (c.a.state) :=
    ((k50.gpr .x25 (by decide) (by decide)).trans ((k49.gpr .x25 (by decide) (by decide)).trans ((k48.gpr .x25 (by decide) (by decide)).trans ((k47 .x25 (by decide)).trans ((k46 .x25 (by decide)).trans ((k45 .x25 (by decide)).trans ((k44.gpr .x25 (by decide) (by decide)).trans ((k43.gpr .x25 (by decide) (by decide)).trans ((k42.gpr .x25 (by decide) (by decide)).trans ((k41.gpr .x25 (by decide) (by decide)).trans cur.state))))))))))
  have out18 : t51.regs.get? .x18 = some (word c.a.index) :=
    ((k50.gpr .x18 (by decide) (by decide)).trans ((k49.gpr .x18 (by decide) (by decide)).trans ((k48.gpr .x18 (by decide) (by decide)).trans ((k47 .x18 (by decide)).trans ((k46 .x18 (by decide)).trans ((k45 .x18 (by decide)).trans ((k44.gpr .x18 (by decide) (by decide)).trans ((k43.gpr .x18 (by decide) (by decide)).trans ((k42.gpr .x18 (by decide) (by decide)).trans ((k41.gpr .x18 (by decide) (by decide)).trans cur.index))))))))))
  have out19 : t51.regs.get? .x19 = some (word i) :=
    ((k50.gpr .x19 (by decide) (by decide)).trans ((k49.gpr .x19 (by decide) (by decide)).trans ((k48.gpr .x19 (by decide) (by decide)).trans ((k47 .x19 (by decide)).trans ((k46 .x19 (by decide)).trans ((k45 .x19 (by decide)).trans ((k44.gpr .x19 (by decide) (by decide)).trans ((k43.gpr .x19 (by decide) (by decide)).trans ((k42.gpr .x19 (by decide) (by decide)).trans ((k41.gpr .x19 (by decide) (by decide)).trans cur.topic))))))))))
  have out20 : t51.regs.get? .x20 = some (word c.a.q.topicCount) :=
    ((k50.gpr .x20 (by decide) (by decide)).trans ((k49.gpr .x20 (by decide) (by decide)).trans ((k48.gpr .x20 (by decide) (by decide)).trans ((k47 .x20 (by decide)).trans ((k46 .x20 (by decide)).trans ((k45 .x20 (by decide)).trans ((k44.gpr .x20 (by decide) (by decide)).trans ((k43.gpr .x20 (by decide) (by decide)).trans ((k42.gpr .x20 (by decide) (by decide)).trans ((k41.gpr .x20 (by decide) (by decide)).trans cur.limit))))))))))
  have out10 : t51.regs.get? .x10 = some (c.a.state) :=
    ((k50.gpr .x10 (by decide) (by decide)).trans ((k49.gpr .x10 (by decide) (by decide)).trans v48))
  have out11 : t51.regs.get? .x11 = some ((c.frame) + 144) :=
    ((k50.gpr .x11 (by decide) (by decide)).trans v49)
  have out12 : t51.regs.get? .x12 = some ((c.frame) + 160) :=
    v50
  have out22 : t51.regs.get? .x22 = some ((c.a.state) + (word (Params.paramsOffset c.a.table i))) :=
    ((k50.gpr .x22 (by decide) (by decide)).trans ((k49.gpr .x22 (by decide) (by decide)).trans ((k48.gpr .x22 (by decide) (by decide)).trans ((k47 .x22 (by decide)).trans ((k46 .x22 (by decide)).trans ((k45 .x22 (by decide)).trans ((k44.gpr .x22 (by decide) (by decide)).trans ((k43.gpr .x22 (by decide) (by decide)).trans v42))))))))
  have slot144 : slotValue c p t51 144 = word c.a.index :=
    ((slotMem k50.mem c p 144).trans ((slotMem k49.mem c p 144).trans ((slotMem k48.mem c p 144).trans ((w47.other e (j:=144) (by decide) (by decide) (by decide)).trans ((w46.other e (j:=144) (by decide) (by decide) (by decide)).trans (w45.here e))))))
  have slot152 : slotValue c p t51 152 = word i :=
    ((slotMem k50.mem c p 152).trans ((slotMem k49.mem c p 152).trans ((slotMem k48.mem c p 152).trans ((w47.other e (j:=152) (by decide) (by decide) (by decide)).trans (w46.here e)))))
  have slot168 : slotValue c p t51 168 = tmp :=
    ((slotMem k50.mem c p 168).trans ((slotMem k49.mem c p 168).trans ((slotMem k48.mem c p 168).trans (w47.here e))))
  exact ⟨t51,(((((((((r41.append r42).append r43).append r44).append r45).append r46).append r47).append r48).append r49).append r50),l51,fr51,⟨⟨out9,out21,out24,out25⟩,out18,out19,out20⟩,out10,out11,out12,out22,slot144,slot152,slot168⟩

end Libp2p.PeerScore.RISCV64
