import Proofs.FanoutListRISCV64Scan
import Proofs.FanoutListRISCV64Enter
import Proofs.FanoutListRISCV64Jump
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg12)

theorem choose (e : Boundary c p s) (h : Entered c p s t) (empty : c.a.q.previous = 0) :
    ∃ u, Segment c.base c.caller t (chooseEvents c) u ∧ ScanAt c p s u (c.base+72) ∧ Choosing c.a (view p u) := by
  have pc := h.ipAt
  rw [if_pos empty] at pc
  have w : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  have l16 : Live c p s t 16 := ⟨h.stable,loaded e h.frame,pc⟩
  let m := storeAdvanced p c.base 16 t (c.a.transfer+16) 0
  have ok : c.writable (c.a.transfer+16) := .inr w
  obtain ⟨st,l17⟩ := l16.store (j:=17) (ptr:=c.a.transfer) (a:=c.a.transfer+16)
    (word:=0) e (.Regidx 0) (.Regidx 12) 16 rfl ok (e.writeAligned _ ok) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans h.transfer)) rfl rfl
  have record : Recorded c (event c.base 16 (some (c.a.transfer+16,8))) t m := by
    apply st.recorded
    change event c.base 16 ((t.regs.get? .x12).map fun a => (a+16#64,8)) = _
    rw [h.transfer]; rfl
  obtain ⟨call,stable⟩ := transferCollect e l17
  let u := enterCollect c.base m
  have mem : view p u = (view p t).write64 (c.a.transfer+16) 0 := store_view e _ _ _ _ _
  have frame : Same c p s u := h.frame.store e ok 0
  refine ⟨u,record (call.recorded (data:=none) rfl (.done _)),
    ⟨⟨stable,frame,by rw [mem]; exact h.saved.edit e w _⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterCollect_other,m,store_other,h.stack]
  · unfold u enterCollect
    rw [read_put_other _ _ _ _ (by decide),read_put,linkCollect]
  all_goals first | (rw [mem]; exact h.fresh.choose e.geometry) |
    simp (disch := decide) only [u,enterCollect_other,m,store_other,h.peers,h.column,h.transfer,h.list]

theorem collect (e : Boundary c p s) (h : Entered c p s t) (empty : c.a.q.previous = 0) :
    ∃ u v, Segment c.base c.caller t (chooseEvents c) u ∧ ScanRun c p (c.base+72) (initial c.a.q) u v ∧
      At c p s v (c.base+72) ∧ Collected c.a (view p v) := by
  obtain ⟨u,ran,entry,pre⟩ := choose e h empty
  obtain ⟨v,scan,atV,_,away,count,items⟩ :=
    invokeScan e entry (.inl rfl) (.inl rfl) pre.inputs pre.transfer
  exact ⟨u,v,ran,scan,atV,pre.scanned e.geometry away count items⟩

end Libp2p.FanoutList.RISCV64
