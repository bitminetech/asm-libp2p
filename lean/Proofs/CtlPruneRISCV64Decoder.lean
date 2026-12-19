import Proofs.CtlPruneRISCV64Prepare
import Models.CtlPruneRISCV64Scan
import Proofs.PbNextRISCV64Equal
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

def answer (c : Call) (pos : Nat) := PbNext.reference (next c.a.q pos)

structure Reply (c : Call) (pos : Nat) (m : Arm64.Memory) : Prop where
  found : m.read64 (c.frame+80) = (answer c pos).found
  field : m.read64 (c.frame+88) = (answer c pos).key >>> 3
  wire : m.read64 (c.frame+96) = (answer c pos).key &&& 7
  value : m.read64 (c.frame+104) = (answer c pos).value
  size : m.read64 (c.frame+112) = (answer c pos).length
  step : m.read64 (c.frame+120) = (answer c pos).next

structure Decoded (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends
    At c p s t (c.base+92) pos f where
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  reply : Reply c pos (view p t)

theorem parserMemory (e : Boundary c p s) (h : Ready c p s t pos f)
    (post : (view p u) = PbNext.layout Arm64.Memory.write64 (view p t) c.io (answer c pos)) :
    Slots c s (view p u) pos f ∧ Inputs c.a (view p u).read64 (view p u).read8 ∧ Reply c pos (view p u) := by
  rw [post]
  simp only [PbNext.layout,Call.io,BitVec.add_assoc]
  have d0 := h.fresh
  have saved0 := h.saved
  have w1 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a1 := (view p t).write64 (c.frame+80) ((answer c pos).found)
  have saved1 : Slots c s a1 pos f := saved0.temp e w1 (temp80 c) _
  have d1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view p t) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w1 _ hx) hy)).inputs e.geometry d0
  have w2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a2 := a1.write64 (c.frame+88) ((answer c pos).key >>> 3)
  have saved2 : Slots c s a2 pos f := saved1.temp e w2 (temp88 c) _
  have d2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w2 _ hx) hy)).inputs e.geometry d1
  have w3 : c.localWord (c.frame+96) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a3 := a2.write64 (c.frame+96) ((answer c pos).key &&& 7)
  have saved3 : Slots c s a3 pos f := saved2.temp e w3 (temp96 c) _
  have d3 : Inputs c.a a3.read64 a3.read8 :=
    (show Untouched c.a a2 a3 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w3 _ hx) hy)).inputs e.geometry d2
  have w4 : c.localWord (c.frame+104) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
  let a4 := a3.write64 (c.frame+104) ((answer c pos).value)
  have saved4 : Slots c s a4 pos f := saved3.temp e w4 (temp104 c) _
  have d4 : Inputs c.a a4.read64 a4.read8 :=
    (show Untouched c.a a3 a4 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w4 _ hx) hy)).inputs e.geometry d3
  have w5 : c.localWord (c.frame+112) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))
  let a5 := a4.write64 (c.frame+112) ((answer c pos).length)
  have saved5 : Slots c s a5 pos f := saved4.temp e w5 (temp112 c) _
  have d5 : Inputs c.a a5.read64 a5.read8 :=
    (show Untouched c.a a4 a5 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w5 _ hx) hy)).inputs e.geometry d4
  have w6 : c.localWord (c.frame+120) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))
  let a6 := a5.write64 (c.frame+120) ((answer c pos).next)
  have saved6 : Slots c s a6 pos f := saved5.temp e w6 (temp120 c) _
  have d6 : Inputs c.a a6.read64 a6.read8 :=
    (show Untouched c.a a5 a6 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w6 _ hx) hy)).inputs e.geometry d5
  refine ⟨saved6,d6,?_⟩
  change Reply c pos a6
  dsimp only [a6,a5,a4,a3,a2,a1]
  constructor
  · rw [(keepStore _ _ (e.isolated _ w6 _ w1 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w5 _ w1 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w4 _ w1 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w3 _ w1 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w2 _ w1 (by simp)).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated _ w6 _ w2 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w5 _ w2 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w4 _ w2 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w3 _ w2 (by simp)).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated _ w6 _ w3 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w5 _ w3 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w4 _ w3 (by simp)).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated _ w6 _ w4 (by simp)).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w5 _ w4 (by simp)).flip).whole]
    exact RandomBlock.store_load _ _ _
  · rw [(keepStore _ _ (e.isolated _ w6 _ w5 (by simp)).flip).whole]
    exact RandomBlock.store_load _ _ _
  · exact RandomBlock.store_load _ _ _

theorem parserFrame (e : Boundary c p s) (h : Ready c p s t pos f)
    (post : u.mem = (PbNext.RISCV64.result (c.scan pos) p t).mem) :
    Same c p s u := by
  have frame0 := h.frame
  have frame1 := Same.store (x:=c.frame+80) e frame0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) ((answer c pos).found)
  have frame2 := Same.store (x:=c.frame+88) e frame1 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) ((answer c pos).key >>> 3)
  have frame3 := Same.store (x:=c.frame+96) e frame2 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) ((answer c pos).key &&& 7)
  have frame4 := Same.store (x:=c.frame+104) e frame3 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) ((answer c pos).value)
  have frame5 := Same.store (x:=c.frame+112) e frame4 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) ((answer c pos).length)
  have frame6 := Same.store (x:=c.frame+120) e frame5 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))) ((answer c pos).next)
  intro a ordinary off
  rw [post]
  simp only [PbNext.RISCV64.result,Call.scan,PbNext.layout,Call.io,BitVec.add_assoc]
  exact frame6 a ordinary off

end Libp2p.CtlPrune.RISCV64
