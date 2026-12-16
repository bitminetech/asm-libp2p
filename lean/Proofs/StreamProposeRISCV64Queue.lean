import Proofs.StreamProposeRISCV64Child
import Proofs.StreamProposeRISCV64Middle
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

def Resume (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some (c.base+104) ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some (status c.q) ∧ t.mem = (result c p s).mem ∧ Frame p c.owned s t ∧
  loadWord p t (c.frame+8) = c.caller

theorem appRun (e : Boundary c p s) (side : c.q.proposals ≠ 0)
    (f : Stable p s t) (h : AppArgs c p s t) :
    ∃ u, StreamMsProto.RISCV64.Run c.app t u ∧ Stable p s u ∧ u.regs.get? .PC = some c.app.caller ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some (status c.q) ∧
      u.mem = (result c p s).mem ∧ Frame p c.owned s u ∧ loadWord p u (c.frame+8) = c.caller := by
  have entry := e.app side t h
  obtain ⟨u,run,⟨st,pc,val,sp,_,mem⟩,fu⟩ := StreamMsProto.RISCV64.verified entry
  obtain ⟨_,_,stack,_,_,eq⟩ := h
  have frame : Frame p c.child t u := by
    unfold Call.child
    simp only [if_neg side]
    exact fu
  have ft : Frame p c.localBytes s t := by
    refine Frame.change ?_ eq
    exact (pairFrame e).trans (stackFrame e (.inr (.inr (.inr (.inl rfl)))) _)
  have stable : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩
  rw [status,result,if_neg side,if_neg side]
  exact ⟨u,run,f.trans stable,pc,sp.trans stack,val,mem.trans (appResult c.app p entry.valid eq),
    (ft.weaken (fun _ i => .inl i)).trans (frame.weaken (fun _ i => .inr i)),
    (frame.wordEq e.returnApart).trans (applicationRead e eq)⟩

theorem gossipRun (e : Boundary c p s) (side : c.q.proposals = 0)
    (f : Stable p s t) (h : GossipArgs c p s t) :
    ∃ u, StreamMsOut.RISCV64.Run c.gossip t u ∧ Stable p s u ∧ u.regs.get? .PC = some c.gossip.caller ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some (status c.q) ∧
      u.mem = (result c p s).mem ∧ Frame p c.owned s u ∧ loadWord p u (c.frame+8) = c.caller := by
  have entry := e.gossip side t h
  obtain ⟨u,run,⟨st,pc,val,sp,_,mem⟩,fu⟩ := StreamMsOut.RISCV64.verified entry
  obtain ⟨_,_,stack,_,_,_,eq⟩ := h
  have frame : Frame p c.child t u := by
    unfold Call.child
    simp only [if_pos side]
    exact fu
  have ft : Frame p c.localBytes s t := by
    refine Frame.change ?_ eq
    exact (encodedFrame e).trans (stackFrame e (.inr (.inr (.inr (.inl rfl)))) _)
  have stable : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩
  rw [status,result,if_pos side,if_pos side]
  exact ⟨u,run,f.trans stable,pc,sp.trans stack,val,mem.trans (gossipResult c.gossip p entry.valid eq),
    (ft.weaken (fun _ i => .inl i)).trans (frame.weaken (fun _ i => .inr i)),
    (frame.wordEq e.returnApart).trans (packedRead e eq)⟩

theorem paths (e : Boundary c p s) (h : Initial c p s t) :
    ∃ u, Path c t u ∧ Resume c p s u := by
  unfold Path
  split
  · rename_i side
    obtain ⟨x,a,fx,hx⟩ := selectFirst e side h
    obtain ⟨y,b,hy,_⟩ := encoder e side fx hx
    obtain ⟨z,d,fz,hz⟩ := middle e hy
    obtain ⟨w,g,st,pc,sp,val,mem,f,lr⟩ := gossipRun e side fz hz
    have l18 : Live c p s w 18 := ⟨st,f.loaded e (fun _ x => x),pc⟩
    obtain ⟨h18,l26⟩ := l18.taken (j:=26) e (jump18 e l18)
    have r18 : Recorded c (event c.base 18) w (redirect c.base 18 26 w) := h18.recorded rfl
    exact ⟨_,⟨x,y,z,w,a,b,d,g,r18 (.done _)⟩,l26.stable,l26.pc,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans sp,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans val,mem,f,lr⟩
  · rename_i side
    obtain ⟨z,a,fz,hz⟩ := appFirst e side h
    obtain ⟨u,g,st,pc,sp,val,mem,f,lr⟩ := appRun e side fz hz
    exact ⟨u,⟨z,a,g⟩,st,pc,sp,val,mem,f,lr⟩
end Libp2p.StreamPropose.RISCV64
